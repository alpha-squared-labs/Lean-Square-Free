/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Arithmetic.Sieve
public import SquareFreeQuintic.Counting.Grids.IntegralGrid
import SquareFreeQuintic.External.OAI.NumberTheory.PowerFree.QuarticBoxes

/-! Counting original pairs with a fixed prime-factor direction. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Filter Polynomial OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

private theorem primeRatio (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime) (ha : a≠0) (hb : b≠0)
    (eqn : a^5*p=b^5*q) : p=q := by
  by_contra diff
  have d := congrArg (fun n : ℕ => n.factorization p) eqn
  have other : q.factorization p=0 := Nat.factorization_eq_zero_of_not_dvd (fun v =>
    diff (((Nat.dvd_prime hq).mp v).resolve_left hp.ne_one))
  simp only [Nat.factorization_mul (pow_ne_zero _ ha) hp.ne_zero,Nat.factorization_mul (pow_ne_zero _ hb) hq.ne_zero,
    Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,hp.factorization_self,other] at d
  omega

/-- Two integral elements with the same conjugate direction and prime norms
times the same ideal-class factor determine the same prime. -/
theorem gridPrimeOfFixedDirection {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    (α β : 𝓞 K) (na : α≠0) (p q m : ℕ) (hp : p.Prime) (hq : q.Prime) (hm : 0 < m)
    (normA : (Algebra.norm ℤ α).natAbs=p*m) (normB : (Algebra.norm ℤ β).natAbs=q*m)
    (c : ℂ) (prop : ∀ i,T.σ i (β:K)=c*T.σ i (α:K)) : p=q := by
  obtain ⟨r,_,hr⟩ := T.proportional_rat α β na c prop
  have clear : (r.den:𝓞 K)*β=(r.num:𝓞 K)*α := by
    apply Subtype.val_injective
    change (r.den:K)*(β:K)=(r.num:K)*(α:K)
    rw [hr,←mul_assoc]
    congr 1
    have rat : (r.den:ℚ)*r=r.num := by
      rw [mul_comm]; exact (eq_div_iff (by exact_mod_cast r.den_ne_zero)).mp r.num_div_den.symm
    simpa only [map_mul,map_natCast,map_intCast] using congrArg (algebraMap ℚ K) rat
  have normInt (z : ℤ) : Algebra.norm ℤ (z:𝓞 K)=z^5 := by
    change Algebra.norm ℤ (algebraMap ℤ (𝓞 K) z)=_
    rw [Algebra.norm_algebraMap,Module.finrank_eq_card_basis T.B,Fintype.card_fin]
  have eqn := congrArg (fun k : 𝓞 K => (Algebra.norm ℤ k).natAbs) clear
  change (Algebra.norm ℤ ((r.den:𝓞 K)*β)).natAbs=(Algebra.norm ℤ ((r.num:𝓞 K)*α)).natAbs at eqn
  rw [map_mul,map_mul,Int.natAbs_mul,Int.natAbs_mul,normB,normA,
    show (r.den:𝓞 K)=((r.den:ℤ):𝓞 K) by simp,normInt,normInt,Int.natAbs_pow,Int.natAbs_pow,Int.natAbs_natCast] at eqn
  have en : r.num.natAbs^5*p=r.den^5*q := Nat.eq_of_mul_eq_mul_right hm (by simpa only [mul_assoc] using eqn.symm)
  have nz : r.num.natAbs≠0 := by
    intro h
    rw [h] at en
    exact (show 0 < r.den^5*q from Nat.mul_pos (Nat.pow_pos r.den_pos) hq.pos).ne' (by simpa using en.symm)
  exact primeRatio p q _ _ hp hq nz r.den_pos.ne' en

/-- For every sufficiently large scale, a fixed prime at least X occurs in
at most five of the original pairs in the dyadic input interval. -/
theorem scaledWindowPairsAtPrime (F : IntPoly) (hf : IrreducibleQuintic F) (A : ℝ) (ha : 0 ≤ A) :
    ∀ᶠ X : ℝ in atTop,∀ p : ℕ,X≤(p:ℝ) → p.Prime →
      (divisionPairs F (A*X) (·=p)).Finite ∧ (divisionPairs F (A*X) (·=p)).ncard≤5 := by
  classical
  obtain ⟨M,good⟩ := eventually_atTop.mp (goodPrimeRoots F hf.2.separable)
  filter_upwards [eventually_ge_atTop (max (M:ℝ) (2*A+1))] with X large p lower prime
  have minP : M≤p := by exact_mod_cast (le_max_left (M:ℝ) (2*A+1)).trans (large.trans lower)
  have ⟨rootEq,rootLe⟩ := good p minP prime
  let q := p^2
  have : NeZero q := ⟨pow_ne_zero _ prime.ne_zero⟩
  let roots := univ.filter (fun z : ZMod q => aeval z F=0)
  let cover := roots.image fun z => (z.val,p)
  have incl : divisionPairs F (A*X) (·=p)⊆(cover : Set (ℕ × ℕ)) := by
    rintro ⟨n,p'⟩ ⟨_,hn,_,rfl,dvd⟩
    have big : 2*A+1≤(p':ℝ) := (le_max_right _ _).trans (large.trans lower)
    have small : n < q := by
      dsimp [q]
      exact_mod_cast (show (n:ℝ)<(p':ℝ)^2 by nlinarith [mul_nonneg ha (sub_nonneg.mpr lower),mul_pos (show 0<(p':ℝ) by exact_mod_cast prime.pos) (show 0<(p':ℝ)-2*A by linarith)])
    have zero : aeval (n:ZMod q) F=0 := by
      rw [show aeval (n:ZMod q) F=((F.eval (n:ℤ):ℤ):ZMod q) by simp [aeval_def],ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa [q] using dvd
    exact mem_image.mpr ⟨(n:ZMod q),mem_filter.mpr ⟨mem_univ _,zero⟩,by simp [ZMod.val_natCast_of_lt small]⟩
  have num : roots.card=rootCount F q := by
    rw [rootCount_eq_natCard,Nat.card_eq_fintype_card,Fintype.card_subtype]
  refine ⟨cover.finite_toSet.subset incl,(Set.ncard_le_ncard incl cover.finite_toSet).trans ?_⟩
  exact (Set.ncard_coe_finset _).le.trans (card_image_le.trans (num.le.trans (rootEq.le.trans (rootLe.trans hf.1.le))))

/-- The unscaled original input window at a fixed prime. -/
theorem windowPairsAtPrime (F : IntPoly) (hf : IrreducibleQuintic F) :
    ∀ᶠ X : ℝ in atTop,∀ p : ℕ,X≤(p:ℝ) → p.Prime →
      (divisionPairs F X (·=p)).Finite ∧ (divisionPairs F X (·=p)).ncard≤5 := by
  simpa using scaledWindowPairsAtPrime F hf 1 zero_le_one

/-- A fixed left direction and ideal class contribute at most five distinct
original pairs in any prime segment with lower endpoint at least X. -/
theorem scaledFixedDirectionPairs (F : IntPoly) (hf : IrreducibleQuintic F) (A : ℝ) (ha : 0 ≤ A) :
    ∀ᶠ X : ℝ in atTop,∀ P : ℝ,X≤P →
    ∀ {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5) (m : ℕ),0 < m →
    ∀ (v : Fin 5 → ℂ) (S : Set (ℕ × ℕ)), S⊆divisionPairs F (A*X) (fun k => P≤(k:ℝ) ∧ (k:ℝ)<2*P) →
      (∀ u∈S,∃ (α : 𝓞 K) (c : ℂ),α≠0 ∧ c≠0 ∧ (Algebra.norm ℤ α).natAbs=u.2*m ∧
        ∀ i,T.σ i (α:K)=c*v i) → S.Finite ∧ S.ncard≤5 := by
  filter_upwards [scaledWindowPairsAtPrime F hf A ha] with X atPrime P lower K _ _ T m hm v S subset rows
  rcases S.eq_empty_or_nonempty with rfl | ⟨u,hu⟩
  · simp
  obtain ⟨α,c,na,nc,normA,dirA⟩ := rows u hu
  have first := subset hu
  obtain ⟨finite,count⟩ := atPrime u.2 (lower.trans first.2.2.2.1.1) first.2.2.1
  have inside : S⊆divisionPairs F (A*X) (·=u.2) := by
    intro w hw
    obtain ⟨β,d,_,_,normB,dirB⟩ := rows w hw
    obtain ⟨lo,hi,prime,_,dvd⟩ := subset hw
    have same := gridPrimeOfFixedDirection T α β na u.2 w.2 m first.2.2.1 prime hm normA normB (d/c)
      (fun i => by rw [dirB,dirA]; field_simp)
    exact ⟨lo,hi,prime,same.symm,dvd⟩
  exact ⟨finite.subset inside,(Set.ncard_le_ncard inside finite).trans count⟩

/-- Apply the fixed-direction bound to the original input interval. -/
theorem fixedPrimeDirectionPairs (F : IntPoly) (hf : IrreducibleQuintic F) :
    ∀ᶠ X : ℝ in atTop,∀ P : ℝ,X≤P →
    ∀ {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5) (m : ℕ),0 < m →
    ∀ (v : Fin 5 → ℂ) (S : Set (ℕ × ℕ)), S⊆divisionPairs F X (fun k => P≤(k:ℝ) ∧ (k:ℝ)<2*P) →
      (∀ u∈S,∃ (α : 𝓞 K) (c : ℂ),α≠0 ∧ c≠0 ∧ (Algebra.norm ℤ α).natAbs=u.2*m ∧
        ∀ i,T.σ i (α:K)=c*v i) → S.Finite ∧ S.ncard≤5 := by
  simpa using scaledFixedDirectionPairs F hf 1 zero_le_one

end
end SquareFreeQuintic
