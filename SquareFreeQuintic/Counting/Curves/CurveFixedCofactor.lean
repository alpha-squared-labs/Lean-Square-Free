/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Curves.CurveCofactorMultiples
import Mathlib.Data.Set.Card.Arithmetic

/-! The constant cofactor projection on the dyadic input interval. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

/-- For a fixed nonzero cofactor and input, the square of the norm fixes
the prime. Thus the input count also bounds the ordered pairs. -/
theorem fixedCofactorPairCount {L : Type} [Field L] [NumberField L] (θ β : 𝓞 L) (nz : β≠0)
    (T : ℝ) (μ m B : ℕ) (hm : 0 < m)
    (count : let ns := {n : ℕ | T < (n : ℝ) ∧ (n : ℝ) ≤ 2*T ∧
        ∃ α : 𝓞 L,α^2*β=(μ:𝓞 L)*((n:𝓞 L)-θ)}
      ns.Finite ∧ ns.ncard≤B) :
    let pairs := {u : ℕ × ℕ | T < (u.1 : ℝ) ∧ (u.1 : ℝ) ≤ 2*T ∧
      ∃ α : 𝓞 L,α^2*β=(μ:𝓞 L)*((u.1:𝓞 L)-θ) ∧ (Algebra.norm ℤ α).natAbs=u.2*m}
    pairs.Finite ∧ pairs.ncard≤B := by
  intro pairs
  let ns := {n : ℕ | T < (n : ℝ) ∧ (n : ℝ) ≤ 2*T ∧
    ∃ α : 𝓞 L,α^2*β=(μ:𝓞 L)*((n:𝓞 L)-θ)}
  have maps : Set.MapsTo Prod.fst pairs ns := by
    rintro ⟨n,p⟩ ⟨lo,hi,α,inc,_⟩
    exact ⟨lo,hi,α,inc⟩
  have inj : Set.InjOn Prod.fst pairs := by
    rintro ⟨n,p⟩ ⟨_,_,α,ai,an⟩ ⟨k,q⟩ ⟨_,_,β',bi,bn⟩ same
    change n = k at same
    subst k
    have squares := mul_right_cancel₀ nz (ai.trans bi.symm)
    have norms := congrArg (fun x : 𝓞 L => (Algebra.norm ℤ x).natAbs) squares
    change (Algebra.norm ℤ (α^2)).natAbs=(Algebra.norm ℤ (β'^2)).natAbs at norms
    rw [map_pow,map_pow,Int.natAbs_pow,Int.natAbs_pow,an,bn] at norms
    have eqn : p*m=q*m := Nat.pow_left_injective (by decide : 2≠0) norms
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_right hm eqn)
  have cards := Set.encard_le_encard_of_injOn maps inj
  rw [←count.1.cast_ncard_eq] at cards
  exact ⟨Set.finite_of_encard_le_coe cards,(Set.ncard_le_ncard_of_injOn _ maps inj count.1).trans count.2⟩

/-- The d₁ = 0 part, uniform in the moving direction and the two scales. -/
theorem curveFixedRightPairs
    {L : Type} [Field L] [NumberField L] (f : IntPoly) (hd : 3 ≤ f.natDegree)
    (θ : 𝓞 L) (model : RootModel f θ) (σ : Fin 5 ≃ (L →ₐ[ℚ] ℂ))
    (μ m : ℕ) (hμ : 0 < μ) (hm : 0 < m) :
    ∃ B : ℕ,∀ A C X P : ℝ,∀ {K : Type} [Field K] [Algebra ℂ K] (D : Branch K) (d : ℕ → ℕ),
      MixedDegrees D 1 d → d 1=0 →
      (curvePairs D σ θ μ m A C X P).Finite ∧ (curvePairs D σ θ μ m A C X P).ncard≤B := by
  classical
  obtain ⟨ℓ,one,live⟩ := cofactorIntegralFunctional f hd θ model
  obtain ⟨B,cofactor⟩ := fixedCofactorDyadic f hd θ model μ hμ
  let M : ℤ := (μ:ℤ)*ℓ θ
  have nonzero : M≠0 := mul_ne_zero (by exact_mod_cast hμ.ne') live
  let menu := Finset.Icc (-|M|) |M|
  refine ⟨menu.card*B,?_⟩
  intro A C X P K _ _ D d mixed van
  let S := curvePairs D σ θ μ m A C X P
  change S.Finite ∧ S.ncard≤_
  rcases S.eq_empty_or_nonempty with empty | ⟨u,hu⟩
  · simp [empty]
  obtain ⟨_,_,_,_,_,_,ref,_,_,_,onRef⟩ := hu
  obtain ⟨v,line⟩ := curveRightPointDirection D d mixed van
  obtain ⟨c,nc,refDir⟩ := line _ _ onRef
  have nr : ref≠0 := by
    intro h
    apply onRef.2.1
    ext i
    simp [h]
  let e := σ.trans (RingHom.equivRatAlgHom L ℂ).symm
  have deg : Module.finrank ℚ L=5 := (NumberField.Embeddings.card L ℂ).symm.trans
    ((Fintype.card_congr e).symm.trans (Fintype.card_fin 5))
  let T := integralEmbeddingChart L 5 deg
  have emb (i : Fin 5) (z : L) : σ (e.symm (T.σ i)) z=T.σ i z :=
    DFunLike.congr_fun (e.apply_symm_apply (T.σ i)) z
  obtain ⟨base,multiple⟩ := integralDirectionMultiples T ref nr
  let fibre (t : ℤ) := {w : ℕ × ℕ | t • base≠0 ∧ A*X < (w.1 : ℝ) ∧ (w.1 : ℝ) ≤ 2*(A*X) ∧ ∃ α : 𝓞 L,
    α^2*(t • base)=(μ:𝓞 L)*((w.1:𝓞 L)-θ) ∧ (Algebra.norm ℤ α).natAbs=w.2*m}
  have bound (t : ℤ) : (fibre t).Finite ∧ (fibre t).ncard≤B := by
    by_cases h : t • base=0
    · have empty : fibre t=∅ := Set.eq_empty_iff_forall_notMem.mpr (fun w hw => hw.1 h)
      simp [empty]
    · simpa only [fibre,ne_eq,h,not_false_eq_true,true_and] using
        fixedCofactorPairCount θ (t • base) h (A*X) μ m B hm (cofactor _ (A*X) h)
  have incl : S ⊆ ⋃ t∈menu,fibre t := by
    intro w hw
    obtain ⟨lo,hi,_,_,_,α,β,inc,normA,_,onD⟩ := hw
    obtain ⟨c',_,dir⟩ := line _ _ onD
    obtain ⟨t,rep⟩ := multiple β (c'/c) (fun i => by rw [←emb,←emb,dir,refDir]; field_simp)
    rw [rep] at inc
    have dvd := cofactorMultipleDivides ℓ one μ w.1 θ α base t inc
    have le : |t|≤|M| := by
      rw [←Int.natCast_natAbs,←Int.natCast_natAbs]
      exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr nonzero) (Int.natAbs_dvd_natAbs.mpr dvd)
    have valid : t∈menu := Finset.mem_Icc.mpr (abs_le.mp le)
    refine Set.mem_iUnion.mpr ⟨t,Set.mem_iUnion.mpr ⟨valid,?_⟩⟩
    refine ⟨?_,lo,by simpa only [mul_assoc] using hi,α,inc,normA⟩
    intro zero
    apply onD.2.1
    ext i
    simp [rep,zero]
  have finite := menu.finite_toSet.biUnion (fun t _ => (bound t).1)
  refine ⟨finite.subset incl,(Set.ncard_le_ncard incl finite).trans ((menu.set_ncard_biUnion_le fibre).trans ?_)⟩
  exact (Finset.sum_le_sum (fun t _ => (bound t).2)).trans_eq (by simp)

end
end SquareFreeQuintic
