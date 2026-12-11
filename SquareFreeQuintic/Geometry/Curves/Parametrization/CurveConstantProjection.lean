/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Curves.FixedPrimeDirection
public import SquareFreeQuintic.Counting.Curves.CurvePairs
import all SquareFreeQuintic.Geometry.Hilbert.HilbertFiltration

/-! A degree-zero left projection and the original dyadic pairs. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Submodule IntermediateField MvPolynomial OAI.QuarticPowerFree
open scoped NumberField Topology
noncomputable section

private theorem leftHilbertLower {K : Type} [Field K] [Algebra ℂ K] (a b : Fin 5 → K) (ha : a 0=1) (hb : b 0=1) (i : Fin 5)
    (tr : Transcendental ℂ (a i)) (l s : ℕ) : l+1≤biHilbert a b l s := by
  classical
  let U := span ℂ (Set.range a)
  let V := span ℂ (Set.range b)
  let W := span ℂ (biMonomialValues a b l s)
  have : Module.Finite ℂ W := Module.Finite.of_fg (fg_span (finiteBiMonomials a b l s))
  have u : 1∈U := ha ▸ (subset_span (Set.mem_range_self 0) : a 0∈U)
  have v : 1∈V := hb ▸ (subset_span (Set.mem_range_self 0) : b 0∈V)
  have mem (j : Fin (l+1)) : a i^j.val∈W := by
    have left := Submodule.mul_mem_mul (U.pow_mem_pow (subset_span (Set.mem_range_self i)) j.val)
      (U.pow_mem_pow u (l-j.val))
    have out := Submodule.mul_mem_mul left (V.pow_mem_pow v s)
    dsimp [W]
    rw [biMonomialSpanPowers]
    simpa only [one_pow,mul_one,←pow_add,Nat.add_sub_of_le (show j.val≤l by omega)] using out
  let cols (j : Fin (l+1)) : W := ⟨a i^j.val,mem j⟩
  let ev := Polynomial.aeval (R := ℂ) (a i)
  have inj := transcendental_iff_injective.mp tr
  have li := ((Polynomial.basisMonomials ℂ).linearIndependent.map' ev.toLinearMap
    (LinearMap.ker_eq_bot.mpr inj)).comp (fun j : Fin (l+1) => j.val) Fin.val_injective
  have li' : LinearIndependent ℂ cols := by
    apply LinearIndependent.of_comp W.subtype
    simpa only [ev,cols,Submodule.subtype_apply,Function.comp_def,Polynomial.coe_basisMonomials,
      Polynomial.monomial_one_right_eq_X_pow,AlgHom.toLinearMap_apply,map_pow,Polynomial.aeval_X] using li
  change l+1≤Module.finrank ℂ W
  simpa only [Fintype.card_fin] using li'.fintype_card_le_finrank

private theorem constantsOfHilbertLimit {K : Type} [Field K] [Algebra ℂ K]
    (a b : Fin 5 → K) (ha : a 0=1) (hb : b 0=1) (B : ℕ)
    (lim : Tendsto (fun k : ℕ => (biHilbert a b ((B+1)*k) k:ℝ)/(k:ℝ)) atTop (𝓝 (B:ℝ))) :
    ∃ v : Fin 5 → ℂ,∀ i,algebraMap ℂ K (v i)=a i := by
  classical
  refine Classical.axiomOfChoice (r := fun i (z : ℂ) => algebraMap ℂ K z=a i) ?_
  intro i
  have alg : IsAlgebraic ℂ (a i) := by
    by_contra tr
    have lower : ((B+1:ℕ):ℝ)≤B := by
      apply ge_of_tendsto lim
      filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
      apply (le_div_iff₀ (by exact_mod_cast hk : 0<(k:ℝ))).mpr
      exact_mod_cast (Nat.le_succ _).trans (leftHilbertLower a b ha hb i tr ((B+1)*k) k)
    exact (Nat.not_succ_le_self B) (by exact_mod_cast lower)
  have inside : a i ∈ algebraicClosure ℂ K := mem_algebraicClosure_iff.mpr alg
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure ℂ K)] at inside
  exact IntermediateField.mem_bot.mp inside

/-- If the left mixed degree of a curve vanishes, all five normalized
generic left coordinates come from the constant field. -/
theorem curveLeftConstants {K : Type} [Field K] [Algebra ℂ K] (D : Branch K) (d : ℕ → ℕ)
    (mixed : MixedDegrees D 1 d) (van : d 0=0) : ∃ a : Fin 5 → ℂ,∀ i,algebraMap ℂ K (a i)=D.a i := by
  apply constantsOfHilbertLimit D.a D.b D.normalized.1 D.normalized.2 (d 1)
  simpa [mixedVolume,Finset.sum_range_succ,van] using mixed (d 1+1) 1 (by omega) (by decide)

/-- The cofactor coordinates are constants when the right mixed degree vanishes. -/
theorem curveRightConstants {K : Type} [Field K] [Algebra ℂ K] (D : Branch K) (d : ℕ → ℕ)
    (mixed : MixedDegrees D 1 d) (van : d 1=0) : ∃ b : Fin 5 → ℂ,∀ i,algebraMap ℂ K (b i)=D.b i := by
  apply constantsOfHilbertLimit D.b D.a D.normalized.2 D.normalized.1 (d 0)
  have swap (k l : ℕ) : biHilbert D.b D.a k l=biHilbert D.a D.b l k := by
    rw [biHilbert,biHilbert,biMonomialSpanPowers,biMonomialSpanPowers,mul_comm]
  simpa [swap,mixedVolume,Finset.sum_range_succ,van] using mixed 1 (d 0+1) (by decide) (by omega)

/-- The left projection of every projective point of this curve is
the same direction. In particular its original prime-square
pairs in a fixed ideal class fall under the five-pair estimate. -/
theorem curveLeftPointDirection {K : Type} [Field K] [Algebra ℂ K] (D : Branch K) (d : ℕ → ℕ)
    (mixed : MixedDegrees D 1 d) (van : d 0=0) :
    ∃ v : Fin 5 → ℂ,∀ x y : Fin 5 → ℂ,onBranch D x y → ∃ c : ℂ,c≠0 ∧ ∀ i,x i=c*v i := by
  obtain ⟨v,eqn⟩ := curveLeftConstants D d mixed van
  refine ⟨v,fun x y point => ?_⟩
  have dir (i) : x i=x 0*v i := by
    let g : BiPoly 5 := X (.inl i)-C (v i)*X (.inl 0)
    have mem : g∈imageIdeal D (Function.Embedding.refl _) := by
      change coneScaleEval _ _ g=0
      simp [g,coneScaleEval,eqn,D.normalized.1]
    have p := point.2.2 g mem
    simpa [g,sub_eq_zero,mul_comm] using p
  refine ⟨x 0,?_,dir⟩
  intro zero
  exact point.1 (funext fun i => by simpa only [zero,zero_mul,Pi.zero_apply] using dir i)

/-- The right projection of every projective point is the same cofactor direction. -/
theorem curveRightPointDirection {K : Type} [Field K] [Algebra ℂ K] (D : Branch K) (d : ℕ → ℕ)
    (mixed : MixedDegrees D 1 d) (van : d 1=0) :
    ∃ v : Fin 5 → ℂ,∀ x y : Fin 5 → ℂ,onBranch D x y → ∃ c : ℂ,c≠0 ∧ ∀ i,y i=c*v i := by
  obtain ⟨v,eqn⟩ := curveRightConstants D d mixed van
  refine ⟨v,fun x y point => ?_⟩
  have dir (i) : y i=y 0*v i := by
    let g : BiPoly 5 := X (.inr i)-C (v i)*X (.inr 0)
    have mem : g∈imageIdeal D (Function.Embedding.refl _) := by
      change coneScaleEval _ _ g=0
      simp [g,coneScaleEval,eqn,D.normalized.2]
    have p := point.2.2 g mem
    simpa [g,sub_eq_zero,mul_comm] using p
  refine ⟨y 0,?_,dir⟩
  intro zero
  exact point.2.1 (funext fun i => by simpa only [zero,zero_mul,Pi.zero_apply] using dir i)

/-- The norm polynomial of the primitive integral root, on every integer input. -/
theorem rootModelNormInput {L : Type} [Field L] [NumberField L] (f : IntPoly)
    (θ : 𝓞 L) (model : RootModel f θ) (n : ℕ) :
    Algebra.norm ℤ ((n : 𝓞 L)-θ)=f.eval (n:ℤ) := by
  let B := PowerBasis.ofAdjoinSimpleEqTop (Algebra.IsIntegral.isIntegral (R := ℚ) (θ:L)) model.2.2
  have gen : B.gen=(θ:L) := PowerBasis.ofAdjoinSimpleEqTop_gen _ _
  have char := charpoly_leftMulMatrix B
  rw [gen,model.2.1] at char
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_norm_int,Algebra.norm_eq_matrix_det B.basis]
  have eval := congrArg (fun g : Polynomial ℚ => g.eval (n:ℚ)) char
  rw [Matrix.eval_charpoly] at eval
  simpa [rationalPolynomial,Matrix.scalar_apply,Polynomial.eval_map,Polynomial.eval₂_at_apply] using eval

/-- Undo inside the arithmetic definition of the curve's pairs. Away from
μ the square of the sampled prime divides the monic input value. -/
theorem curvePairSquareDivides {L : Type} [Field L] [NumberField L] (f : IntPoly)
    (θ : 𝓞 L) (model : RootModel f θ) (μ m n p : ℕ) (prime : p.Prime) (away : ¬p∣μ)
    (α β : 𝓞 L) (inc : α^2*β=(μ:𝓞 L)*((n:𝓞 L)-θ))
    (normA : (Algebra.norm ℤ α).natAbs=p*m) : (p:ℤ)^2 ∣ f.eval (n:ℤ) := by
  have normDiv : (p:ℤ) ∣ Algebra.norm ℤ α := Int.natAbs_dvd_natAbs.mp (by simp [normA])
  have eqn := congrArg (Algebra.norm ℤ) inc
  rw [map_mul,map_mul,map_pow,Algebra.norm_natCast,rootModelNormInput f θ model] at eqn
  have both := dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd normDiv 2) (Algebra.norm ℤ β)
  rw [eqn] at both
  have intPrime : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using prime)
  have cop := intPrime.coprime_iff_not_dvd.mpr (fun v => away (Int.natCast_dvd_natCast.mp v))
  exact (cop.pow_left.pow_right).dvd_of_dvd_mul_left both

/-- Any k left directions, in particular the fibres of k projective
parameters, support at most 5k original ordered pairs. -/
theorem curveFiniteLeftDirections {L : Type} [Field L] [NumberField L] (f : IntPoly)
    (θ : 𝓞 L) (model : RootModel f θ) (σ : Fin 5 ≃ (L →ₐ[ℚ] ℂ))
    (μ m : ℕ) (hμ : 0 < μ) (hm : 0 < m) (A C : ℝ) (ha : 0 ≤ A) :
    ∀ᶠ X : ℝ in atTop,∀ P : ℝ,X≤P →
    ∀ {K : Type} [Field K] [Algebra ℂ K] (D : Branch K), D.f=f →
    ∀ (k : ℕ) (v : Fin k → Fin 5 → ℂ) (S : Set (ℕ × ℕ)), S⊆curvePairs D σ θ μ m A C X P →
      (∀ u∈S,∃ (j : Fin k) (α : 𝓞 L) (c : ℂ),α≠0 ∧ c≠0 ∧
        (Algebra.norm ℤ α).natAbs=u.2*m ∧ ∀ i,σ i (α:L)=c*v j i) →
      S.Finite ∧ S.ncard≤5*k := by
  classical
  by_cases hf : IrreducibleQuintic f
  · let e := σ.trans (RingHom.equivRatAlgHom L ℂ).symm
    have deg : Module.finrank ℚ L=5 := (NumberField.Embeddings.card L ℂ).symm.trans
      ((Fintype.card_congr e).symm.trans (Fintype.card_fin 5))
    let T := integralEmbeddingChart L 5 deg
    let index (i : Fin 5) := e.symm (T.σ i)
    have embedding (i : Fin 5) (z : L) : σ (index i) z=T.σ i z :=
      DFunLike.congr_fun (e.apply_symm_apply (T.σ i)) z
    filter_upwards [scaledFixedDirectionPairs f hf A ha,eventually_gt_atTop (μ:ℝ)] with X bound large P lo K _ _ D _ k v S subset rows
    let fibre (j : Fin k) : Set (ℕ × ℕ) := {u | u∈S ∧ ∃ (α : 𝓞 L) (c : ℂ),
      α≠0 ∧ c≠0 ∧ (Algebra.norm ℤ α).natAbs=u.2*m ∧ ∀ i,σ i (α:L)=c*v j i}
    have inside : S⊆⋃ j,fibre j := fun u hu => by
      obtain ⟨j,rep⟩ := rows u hu
      exact Set.mem_iUnion.mpr ⟨j,hu,rep⟩
    have each (j : Fin k) : (fibre j).Finite ∧ (fibre j).ncard≤5 := by
      apply bound P lo T m hm (v j ∘ index)
      · rintro ⟨n,p⟩ ⟨hs,_⟩
        obtain ⟨lx,hx,prime,lp,hp,α,β,eqn,normA,_⟩ := subset hs
        have lt : μ<p := by exact_mod_cast large.trans_le (lo.trans lp)
        exact ⟨lx,by linarith,prime,⟨lp,hp⟩,
          curvePairSquareDivides f θ model μ m n p prime (Nat.not_dvd_of_pos_of_lt hμ lt) α β eqn normA⟩
      · rintro u ⟨_,α,c,nz,nc,normA,same⟩
        exact ⟨α,c,nz,nc,normA,fun i => (embedding i α).symm.trans (same (index i))⟩
    have finite := Set.finite_iUnion (fun j => (each j).1)
    refine ⟨finite.subset inside,(Set.ncard_le_ncard inside finite).trans ((Set.ncard_iUnion_le_of_fintype fibre).trans ?_)⟩
    simpa [Nat.mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun j _ => (each j).2)
  · exact Filter.Eventually.of_forall fun X P _ K _ _ D eqn => False.elim (hf (eqn ▸ D.quintic))

/-- The zero left degree alternative for the actual scaled curvePairs.
The scale threshold precedes the moving curve, degrees and all P ≥ X. -/
theorem curveFixedLeftPairs {L : Type} [Field L] [NumberField L] (f : IntPoly)
    (θ : 𝓞 L) (model : RootModel f θ) (σ : Fin 5 ≃ (L →ₐ[ℚ] ℂ))
    (μ m : ℕ) (hμ : 0 < μ) (hm : 0 < m) (A C : ℝ) (ha : 0 ≤ A) :
    ∀ᶠ X : ℝ in atTop,∀ P : ℝ,X≤P →
    ∀ {K : Type} [Field K] [Algebra ℂ K] (D : Branch K) (d : ℕ → ℕ),
    D.f=f → MixedDegrees D 1 d → d 0=0 →
      (curvePairs D σ θ μ m A C X P).Finite ∧ (curvePairs D σ θ μ m A C X P).ncard≤5 := by
  filter_upwards [curveFiniteLeftDirections f θ model σ μ m hμ hm A C ha] with X bound P lo K _ _ D d eqn mixed van
  obtain ⟨v,line⟩ := curveLeftPointDirection D d mixed van
  apply (by simpa only [Nat.mul_one] using bound P lo D eqn 1 (fun _ => v) _ Set.Subset.rfl)
  rintro ⟨n,p⟩ ⟨_,_,_,_,_,α,β,_,normA,_,onD⟩
  obtain ⟨c,nc,same⟩ := line _ _ onD
  have nz : α≠0 := by
    intro h
    apply onD.1
    ext i
    simp [h]
  exact ⟨0,α,c,nz,nc,normA,same⟩

end
end SquareFreeQuintic
