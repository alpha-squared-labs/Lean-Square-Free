/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Divisors.CurveSampledDivisor

/-! A bound on the original pair count or one divisor certificate for all parameter rows. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Filter OAI.QuarticPowerFree MvPolynomial
open scoped NumberField
noncomputable section

/-- The original dyadic pair set is finite in both coordinates. -/
theorem curvePairsFinite {K L : Type} [Field K] [Algebra ℂ K] [Field L] [NumberField L]
    (D : Branch K) (σ : Fin 5 ≃ (L →ₐ[ℚ] ℂ)) (θ : 𝓞 L) (μ m : ℕ) (A C X P : ℝ) :
    (curvePairs D σ θ μ m A C X P).Finite := by
  apply ((Set.finite_Iic ⌊2*A*X⌋₊).prod (Set.finite_Iic ⌊2*P⌋₊)).subset
  rintro u ⟨_,hi,_,_,hp,_⟩
  exact ⟨Nat.le_floor hi,Nat.le_floor hp.le⟩

private theorem directionsOfRows {L : Type} [Field L] [NumberField L] (T : IntegralEmbeddingChart L 5)
    (σ : Fin 5 ≃ (L →ₐ[ℚ] ℂ)) (ord : ∀ i x,T.σ i x=σ i x) (θ : 𝓞 L) (μ m a b : ℕ)
    (F : CurveParameterForms a b) (H : ℝ) (S : Set (ℕ × ℕ)) (finite : S.Finite)
    (row : ∀ u : S,CurveParameterRow T θ μ m F H u.val) (hm : 0 < m) (prime : ∀ u∈S,u.2.Prime) :
    (∃ (n : ℕ) (u : Fin n → S), (∀ r,(row (u r)).t≠0) ∧
      Function.Injective (fun r => ((row (u r)).s:ℂ)/((row (u r)).t:ℂ)) ∧ 2*max a b<n) ∨
    ∃ (k : ℕ) (v : Fin k → Fin 5 → ℂ),k≤2*max a b+1 ∧
      ∀ u∈S,∃ (j : Fin k) (α : 𝓞 L) (c : ℂ),α≠0 ∧ c≠0 ∧
        (Algebra.norm ℤ α).natAbs=u.2*m ∧ ∀ i,σ i (α:L)=c*v j i := by
  classical
  let := finite.fintype
  let ratio (u : S) := ((row u).s:ℂ)/((row u).t:ℂ)
  let finiteRows := univ.filter (fun u : S => (row u).t≠0)
  let values := finiteRows.image ratio
  have representative (x : ↥values) : ∃ u : S,(row u).t≠0 ∧ ratio u=x.val := by
    obtain ⟨u,hu,eqn⟩ := mem_image.mp x.property
    exact ⟨u,(mem_filter.mp hu).2,eqn⟩
  choose pick chart val using representative
  by_cases many : 2*max a b<values.card
  · let e := (Fintype.equivFinOfCardEq (show Fintype.card ↥values=values.card by simp)).symm
    refine Or.inl ⟨values.card,pick ∘ e,fun r => chart (e r),?_,many⟩
    intro r s eqn
    apply e.injective
    exact Subtype.ext ((val (e r)).symm.trans (eqn.trans (val (e s))))
  let Tag := Option ↥values
  let k := Fintype.card Tag
  let label := Fintype.equivFin Tag
  let z (j : Tag) : Fin 2 → ℂ := j.elim ![1,0] (fun x => ![x.val,1])
  let dir (j : Fin k) := T.A.mulVec (fun i => eval (z (label.symm j)) (F.left i))
  refine Or.inr ⟨k,dir,?_,?_⟩
  · have card : k=values.card+1 := by simp [k,Tag]
    omega
  intro u hu
  let r := row ⟨u,hu⟩
  have primitive : r.s≠0 ∨ r.t≠0 := by
    by_contra! zero
    have bad := r.primitive
    exact not_isCoprime_zero_zero (by simpa only [zero.1,zero.2] using bad : IsCoprime (0:ℤ) 0)
  have normalized : ∃ (j : Tag) (c : ℂ),c≠0 ∧ (![(r.s:ℂ),(r.t:ℂ)] : Fin 2 → ℂ)=c • z j := by
    by_cases inf : r.t=0
    · have ns : r.s≠0 := primitive.resolve_right (not_not.mpr inf)
      refine ⟨none,(r.s:ℂ),by exact_mod_cast ns,?_⟩
      funext i; fin_cases i <;> simp [z,inf]
    · have mem : ratio ⟨u,hu⟩∈values := mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,inf⟩,rfl⟩
      have nt : (r.t:ℂ)≠0 := by exact_mod_cast inf
      refine ⟨some ⟨_,mem⟩,(r.t:ℂ),nt,?_⟩
      funext i; fin_cases i
      · change (r.s:ℂ)=(r.t:ℂ)*((r.s:ℂ)/(r.t:ℂ))
        field_simp
      · change (r.t:ℂ)=(r.t:ℂ)*1; ring
  obtain ⟨j,c,nc,eqn⟩ := normalized
  let u₀ := r.cA*c^a
  have prop : (fun i => (T.coord r.α i:ℂ))=u₀ • (fun i => eval (z j) (F.left i)) := by
    funext i
    rw [r.left,eqn,(F.left_degree i).eval_smul]
    change _=(r.cA*c^a)*_
    ring
  have nz : r.α≠0 := by
    intro dead
    have norm := r.normA
    exact (Nat.mul_ne_zero (prime u hu).ne_zero hm.ne') (by simpa [dead] using norm.symm)
  refine ⟨label j,r.α,u₀,nz,mul_ne_zero r.scaleA (pow_ne_zero _ nc),r.normA,fun i => ?_⟩
  have rep := T.embedding r.α
  rw [prop,Matrix.mulVec_smul] at rep
  symm
  simpa only [dir,Equiv.symm_apply_apply,ord,Pi.smul_apply,smul_eq_mul] using congrFun rep i

/-- With integral parameter rows at large `X`, the pair count is at most
`5 * (2 * max a b + 1)` or all rows share one divisor certificate. -/
theorem curvePairBoundOrDivisorCertificateOfRows {L : Type} [Field L] [NumberField L] (T : IntegralEmbeddingChart L 5)
    (f : IntPoly) (degree : 3≤f.natDegree) (θ : 𝓞 L) (model : RootModel f θ)
    (σ : Fin 5 ≃ (L →ₐ[ℚ] ℂ)) (ord : ∀ i x,T.σ i x=σ i x) (μ m : ℕ) (hμ : 0 < μ) (hm : 0 < m)
    (A C : ℝ) (hA : 0≤A) :
    ∃ (ℓ : 𝓞 L →ₗ[ℤ] ℤ) (C₀ : ℤ),ℓ 1=0 ∧ ℓ θ≠0 ∧ C₀= -((μ:ℤ)*ℓ θ) ∧ C₀≠0 ∧
      ∀ᶠ X : ℝ in atTop,∀ P : ℝ,X≤P →
      ∀ {K : Type} [Field K] [Algebra ℂ K] (D : Branch K),D.f=f →
      ∀ {a b : ℕ} (F : CurveParameterForms a b) (H : ℝ),0<a → 0<b → 1≤H →
      let S := curvePairs D σ θ μ m A C X P
      (∀ w∈S, Nonempty (CurveParameterRow T θ μ m F H w)) →
      S.ncard≤5*(2*max a b+1) ∨ CurveDivisorCertificate T θ μ m ℓ C₀ F H := by
  classical
  obtain ⟨ℓ,C₀,ann,nt,ceq,nc,cert⟩ := curveDivisorCertificateOfDistinctSamples T f degree θ model μ hμ
  refine ⟨ℓ,C₀,ann,nt,ceq,nc,?_⟩
  filter_upwards [curveFiniteLeftDirections f θ model σ μ m hμ hm A C hA] with X bounded P lo K _ _ D eqn a b F H ha hb one S rows
  let row (v : S) := (rows v v.property).some
  rcases directionsOfRows T σ ord θ μ m _ _ F H S (curvePairsFinite ..) row hm (fun _ hu => hu.2.2.1) with many | few
  · obtain ⟨n,u,finite,inj,num⟩ := many
    exact Or.inr (cert _ _ m F H ha hb one (fun r => (u r).val) (fun r => row (u r))
      finite inj (by simpa only [Fintype.card_fin] using num))
  · obtain ⟨k,v,small,menu⟩ := few
    exact Or.inl ((bounded P lo D eqn k v S Set.Subset.rfl menu).2.trans (Nat.mul_le_mul_left _ small))

/-- Choose the integral chart and functional before the input scale and moving
curve. For each curve with positive degrees and a degree-one projection,
construct parameter forms and integral rows. Their original pair count is at
most `5 * (2 * max a b + 1)` or every row is covered by one divisor certificate. -/
theorem curveLinearProjectionPairBoundOrDivisorCertificate {L : Type} [Field L] [NumberField L] (f : IntPoly) (degree : 3≤f.natDegree)
    (θ : 𝓞 L) (model : RootModel f θ) (σ : Fin 5 ≃ (L →ₐ[ℚ] ℂ)) (μ m : ℕ)
    (hμ : 0 < μ) (hm : 0 < m) (A C : ℝ) (hA : 0≤A) (hC : 0≤C) :
    ∃ (T : IntegralEmbeddingChart L 5) (E : ℝ) (ℓ : 𝓞 L →ₗ[ℤ] ℤ) (C₀ : ℤ),
      1≤E ∧ (∀ i x,T.σ i x=σ i x) ∧ ℓ 1=0 ∧ ℓ θ≠0 ∧ C₀= -((μ:ℤ)*ℓ θ) ∧ C₀≠0 ∧
      ∀ᶠ X : ℝ in atTop,∀ P : ℝ,X≤P →
      ∀ {K : Type} [Field K] [Algebra ℂ K] (D : Branch K) (d : ℕ → ℕ),D.f=f → MixedDegrees D 1 d →
      0<d 0 → 0<d 1 → (d 0=1 ∨ d 1=1) →
      ∃ F : CurveParameterForms (d 0) (d 1),let S := curvePairs D σ θ μ m A C X P
        let H := curveParameterHeight E C X P
        curveFormsCover T D F ∧ CurveRowsInWindow T D σ θ μ m F E C X P S ∧
        (S.ncard≤5*(2*max (d 0) (d 1)+1) ∨ CurveDivisorCertificate T θ μ m ℓ C₀ F H) := by
  classical
  obtain ⟨T,E,one,ord,graph⟩ := curveOriginalGraph σ
  obtain ⟨ℓ,C₀,ann,nt,ceq,nc,cert⟩ := curvePairBoundOrDivisorCertificateOfRows T f degree θ model σ ord μ m hμ hm A C hA
  refine ⟨T,E,ℓ,C₀,one,ord,ann,nt,ceq,nc,?_⟩
  filter_upwards [cert,eventually_ge_atTop (0:ℝ)] with X cert pos P lo K _ _ D d eqn mixed ha hb linear
  obtain ⟨F,cover,actual⟩ := graph D d mixed linear
  have rows := actual θ μ m A C X P hC pos (pos.trans lo)
  exact ⟨F,cover,rows,cert P lo D eqn F _ ha hb (le_max_left ..) (fun w hw => ⟨(rows w hw).choose⟩)⟩

end
end SquareFreeQuintic
