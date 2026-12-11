/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Poles.CurveExceptionalChart
public import SquareFreeQuintic.Counting.Curves.CurveSexticUnion
public import SquareFreeQuintic.Counting.Curves.CurveFixedCofactor
public import SquareFreeQuintic.Geometry.Curves.Poles.CurvePoleClassification
public import SquareFreeQuintic.Counting.Curves.CurveWeightedCount
public import SquareFreeQuintic.Geometry.Curves.Poles.CurveInfinityExistence
public import SquareFreeQuintic.Geometry.Curves.Poles.CurveInfinityFunctional

@[expose] public section
namespace SquareFreeQuintic
open Filter Polynomial
open scoped NumberField
noncomputable section

variable {K : Type} [Field K] [Algebra ℂ K]
variable {L : Type} [Field L] [NumberField L]

/-- A pure power of the pulled-back infinity equation gives one projective
point on the original branch, in its embedding coordinates. -/
theorem curveSinglePoleInfinity (D : Branch K) (d : ℕ → ℕ) (mixed : MixedDegrees D 1 d)
    (linear : d 0=1) (T : OAI.QuarticPowerFree.IntegralEmbeddingChart L 5)
    (θ : 𝓞 L) (μ m : ℕ) (ℓ : 𝓞 L →ₗ[ℤ] ℤ) (ann : ℓ 1=0) (C₀ : ℤ)
    (F : CurveParameterForms (d 0) (d 1)) (H : ℝ) (cost : ℕ → Prop) (cover : curveFormsCover T D F)
    (slices : CurvePoleSlices T θ μ m ℓ C₀ F H cost) : uniqueInfinity D := by
  obtain ⟨x,y,pt,inf⟩ := curveInfinityExists D d mixed linear
  obtain ⟨A,B,all⟩ := curveSinglePoleInfinityPoint D T θ μ m ℓ ann C₀ F H cost cover slices
  obtain ⟨l,r,lx,ry⟩ := all x y pt inf
  refine ⟨x,y,pt,inf,?_⟩
  intro x' y' pt' inf'
  obtain ⟨l',r',lx',ry'⟩ := all x' y' pt' inf'
  refine ⟨l'/l,r'/r,?_⟩
  intro i
  rw [lx,ry,lx',ry']
  simp [Pi.smul_apply,smul_eq_mul,←mul_assoc]

/-- With a form cover, integral rows and single-pole slices for degree `(1,b)` with `b ≥ 4`,
the count is `O(X^ε)` or the curve has unique infinity and satisfies the weighted bound. -/
theorem curveSinglePoleCount (f : IntPoly) (θ : 𝓞 L) (_hθ : RootModel f θ) (σ : Fin 5 ≃ (L →ₐ[ℚ] ℂ))
    (μ m M : ℕ) (hμ : 0 < μ) (hm : 0 < m) (A C ε : ℝ) (_hA : 1 ≤ A) (hC : 0 < C) (hε : 0 < ε)
    (T : OAI.QuarticPowerFree.IntegralEmbeddingChart L 5) (E : ℝ) (ℓ : 𝓞 L →ₗ[ℤ] ℤ) (C₀ : ℤ)
    (one : 1≤E) (_ord : ∀ i x,T.σ i x=σ i x) (ann : ℓ 1=0) (_nt : ℓ θ≠0)
    (_ceq : C₀= -((μ:ℤ)*ℓ θ)) (_nc : C₀≠0) :
    ∃ B : ℝ,0 < B ∧ ∀ᶠ X : ℝ in atTop,∀ P : ℝ,X≤P → P≤X^(5/2:ℝ) →
    ∀ (K : Type) [Field K] [Algebra ℂ K] (D : Branch K) (d : ℕ → ℕ),
      D.f=f → D.θ=(fun i => σ i (θ:L)) → Algebra.trdeg ℂ K=1 → MixedDegrees D 1 d →
      d 0+d 1≤M → d 0=1 → 3*d 0+1≤d 1 → ∀ F : CurveParameterForms (d 0) (d 1),
      let S := curvePairs D σ θ μ m A C X P
      let H := curveParameterHeight E C X P
      curveFormsCover T D F → CurveRowsInWindow T D σ θ μ m F E C X P S →
      CurvePoleSlices T θ μ m ℓ C₀ F H (fun k => (k:ℝ)≤X^(ε/2)) →
      (S.ncard:ℝ)≤B*X^ε ∨ (uniqueInfinity D ∧ 3*d 0+1≤d 1 ∧
        (S.ncard:ℝ)≤B*(X*P^(-2/5:ℝ))^(1/(d 1:ℝ))*X^ε) := by
  obtain ⟨B,live,all⟩ := curveSinglePoleWeightedCount T σ θ μ m M hμ hm ℓ C₀ E C ε (zero_le_one.trans one) hC.le hε
  refine ⟨B,live,?_⟩
  filter_upwards [all] with X all P lo hi K _ _ D d _ _ _ mixed cap linear gap F S H cover rows slices
  have pole := curveSinglePoleInfinity D d mixed linear T θ μ m ℓ ann C₀ F H _ cover slices
  exact Or.inr ⟨pole,gap,all P lo hi D F cap linear (by omega) S (curvePairsFinite ..) rows slices⟩

/-- With a divisor certificate on the original rows, the count is `O(X^ε)` or the curve
has unique infinity, right degree at least `3*d 0+1`, and the weighted count bound. -/
theorem curveDivisorPoleCount (f : IntPoly) (θ : 𝓞 L) (hθ : RootModel f θ) (σ : Fin 5 ≃ (L →ₐ[ℚ] ℂ))
    (μ m M : ℕ) (hμ : 0 < μ) (hm : 0 < m) (A C ε : ℝ) (hA : 1 ≤ A) (hC : 0 < C) (hε : 0 < ε)
    (T : OAI.QuarticPowerFree.IntegralEmbeddingChart L 5) (E : ℝ) (ℓ : 𝓞 L →ₗ[ℤ] ℤ) (C₀ : ℤ)
    (one : 1≤E) (ord : ∀ i x,T.σ i x=σ i x) (ann : ℓ 1=0) (nt : ℓ θ≠0)
    (ceq : C₀= -((μ:ℤ)*ℓ θ)) (nc : C₀≠0) :
    ∃ B : ℝ,0 < B ∧ ∀ᶠ X : ℝ in atTop,∀ P : ℝ,X≤P → P≤X^(5/2:ℝ) →
    ∀ (K : Type) [Field K] [Algebra ℂ K] (D : Branch K) (d : ℕ → ℕ),
      D.f=f → D.θ=(fun i => σ i (θ:L)) → Algebra.trdeg ℂ K=1 → MixedDegrees D 1 d →
      d 0+d 1≤M → 0<d 0 → 0<d 1 → (d 0=1 ∨ d 1=1) → ∀ F : CurveParameterForms (d 0) (d 1),
      let S := curvePairs D σ θ μ m A C X P
      let H := curveParameterHeight E C X P
      curveFormsCover T D F → CurveRowsInWindow T D σ θ μ m F E C X P S →
      CurveDivisorCertificate T θ μ m ℓ C₀ F H →
      (S.ncard:ℝ)≤B*X^ε ∨ (uniqueInfinity D ∧ 3*d 0+1≤d 1 ∧
        (S.ncard:ℝ)≤B*(X*P^(-2/5:ℝ))^(1/(d 1:ℝ))*X^ε) := by
  obtain ⟨V,vp,ordinary⟩ := curvePoleDegreeDichotomy f θ hθ σ μ m M hμ hm A C ε
    (zero_le_one.trans hA) hC.le hε T E (zero_le_one.trans one) ord ℓ C₀ ann ceq
  obtain ⟨W,wp,remaining⟩ := curveSinglePoleCount f θ hθ σ μ m M hμ hm A C ε hA hC hε
    T E ℓ C₀ one ord ann nt ceq nc
  refine ⟨max V W,vp.trans_le (le_max_left ..),?_⟩
  filter_upwards [ordinary,remaining,eventually_ge_atTop (1:ℝ)] with X classify rem oneX P lo hi K _ _ D d eqn roots dim mix deg ha hb linear F S H cover rows cert
  have xp := zero_le_one.trans oneX
  have scale := Real.rpow_nonneg xp ε
  rcases classify P lo hi D eqn roots F deg ha hb linear rows cert with good | ⟨left,gap,slices⟩
  · exact Or.inl (good.trans (mul_le_mul_of_nonneg_right (le_max_left ..) scale))
  · rcases rem P lo hi K D d eqn roots dim mix deg left gap F cover rows slices with small | ⟨pole,db,n⟩
    · exact Or.inl (small.trans (mul_le_mul_of_nonneg_right (le_max_right ..) scale))
    · refine Or.inr ⟨pole,db,n.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) ?_) scale)⟩
      exact Real.rpow_nonneg (mul_nonneg xp (Real.rpow_nonneg (xp.trans lo) _)) _

/-- Estimate for a curve with two positive degrees and a degree-one projection. -/
theorem curveLinearEndpoint (f : IntPoly) (θ : 𝓞 L) (hθ : RootModel f θ) (σ : Fin 5 ≃ (L →ₐ[ℚ] ℂ))
    (μ m M : ℕ) (hμ : 0 < μ) (hm : 0 < m) (A C ε : ℝ) (hA : 1 ≤ A) (hC : 0 < C) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℝ in atTop, ∀ P : ℝ, X ≤ P → P ≤ X^(5/2 : ℝ) →
    ∀ (K : Type) [Field K] [Algebra ℂ K] (D : Branch K) (d : ℕ → ℕ),
      D.f = f → D.θ = (fun i => σ i (θ : L)) → Algebra.trdeg ℂ K = 1 →
      MixedDegrees D 1 d → d 0 + d 1 ≤ M → 0 < d 0 → 0 < d 1 →
      let N : ℝ := (curvePairs D σ θ μ m A C X P).ncard
      (d 0 = 1 ∨ d 1 = 1) → N ≤ B*X^ε ∨
        (uniqueInfinity D ∧ 3*d 0+1 ≤ d 1 ∧
          N ≤ B * (X * P^(-2/5 : ℝ))^(1/(d 1 : ℝ)) * X^ε) := by
  by_cases hd : 3≤f.natDegree
  · obtain ⟨T,E,ℓ,C₀,one,ord,ann,nt,ceq,nc,all⟩ :=
      curveLinearProjectionPairBoundOrDivisorCertificate f hd θ hθ σ μ m hμ hm A C (zero_le_one.trans hA) hC.le
    obtain ⟨B,pos,count⟩ := curveDivisorPoleCount f θ hθ σ μ m M hμ hm A C ε hA hC hε T E ℓ C₀ one ord ann nt ceq nc
    let W : ℝ := max B ((5*(2*M+1):ℕ):ℝ)
    have bw : B≤W := le_max_left ..
    refine ⟨W,pos.trans_le bw,?_⟩
    filter_upwards [all,count,eventually_ge_atTop (1:ℝ)] with X all count one P lo hi K _ _ D d poly roots dim mixed cap ha hb
    intro N linear
    obtain ⟨F,cover,rows,few|cert⟩ := all P lo D d poly mixed ha hb linear
    · left
      have small : max (d 0) (d 1)≤M := max_le (by omega) (by omega)
      have n : (curvePairs D σ θ μ m A C X P).ncard≤5*(2*M+1) := few.trans (by omega)
      exact (show N≤((5*(2*M+1):ℕ):ℝ) by dsimp only [N]; exact_mod_cast n).trans ((le_max_right ..).trans
        (le_mul_of_one_le_right (pos.trans_le bw).le (Real.one_le_rpow one hε.le)))
    · have pX : 0≤X^ε := Real.rpow_nonneg (zero_le_one.trans one) _
      rcases count P lo hi K D d poly roots dim mixed cap ha hb linear F cover rows cert with low | ⟨pole,deg,high⟩
      · exact Or.inl (low.trans (mul_le_mul_of_nonneg_right bw pX))
      · refine Or.inr ⟨pole,deg,high.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right bw ?_) pX)⟩
        exact Real.rpow_nonneg (mul_nonneg (zero_le_one.trans one) (Real.rpow_nonneg (zero_le_one.trans (one.trans lo)) _)) _
  · refine ⟨1,one_pos,Filter.Eventually.of_forall fun X P _ _ K _ _ D d eqn => ?_⟩
    exact False.elim (hd (by rw [←eqn,D.quintic.1]; decide))

/-- One bound constant works for all moving curves of bounded degree and `X ≤ P ≤ X^(5/2)`.
The exceptional single-pole estimate uses cofactor height `X * P^(-2/5)`. -/
theorem curveEndpoint
    (f : IntPoly) (θ : 𝓞 L) (hθ : RootModel f θ) (σ : Fin 5 ≃ (L →ₐ[ℚ] ℂ))
    (μ m M : ℕ) (hμ : 0 < μ) (hm : 0 < m) (A C ε : ℝ) (hA : 1 ≤ A) (hC : 0 < C) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℝ in atTop, ∀ P : ℝ, X ≤ P → P ≤ X^(5/2 : ℝ) →
    ∀ (K : Type) [Field K] [Algebra ℂ K] (D : Branch K) (d : ℕ → ℕ),
      D.f = f → D.θ = (fun i => σ i (θ : L)) → Algebra.trdeg ℂ K = 1 →
      MixedDegrees D 1 d → d 0 + d 1 ≤ M →
      let N : ℝ := (curvePairs D σ θ μ m A C X P).ncard
      ((d 0 = 0 ∨ d 1 = 0) → N ≤ B) ∧
      ((d 0 = 1 ∨ d 1 = 1) → N ≤ B*X^ε ∨
        (uniqueInfinity D ∧ 3*d 0+1 ≤ d 1 ∧
          N ≤ B * (X * P^(-2/5 : ℝ))^(1/(d 1 : ℝ)) * X^ε)) ∧
      (2*d 0 + d 1 < 6 → N ≤ B*X^ε) := by
  by_cases hd : 3 ≤ f.natDegree
  · obtain ⟨B,pos,positive⟩ := curveLinearEndpoint f θ hθ σ μ m M hμ hm A C ε hA hC hε
    obtain ⟨R,right⟩ := curveFixedRightPairs f hd θ hθ σ μ m hμ hm
    obtain ⟨U,_,subSix⟩ := curvePositiveSubSixCount f θ hθ σ μ m hμ hm A C ε (zero_le_one.trans hA) hC.le hε
    let H : ℝ := max (max B U) (max 5 R)
    have HB : B≤H := (le_max_left B U).trans (le_max_left ..)
    have Hpos := pos.trans_le HB
    refine ⟨H,Hpos,?_⟩
    filter_upwards [positive,subSix,curveFixedLeftPairs f θ hθ σ μ m hμ hm A C (by linarith),eventually_ge_atTop (1:ℝ)]
      with X estimates subSix left one P lo hi K _ _ D d poly roots dim mix cap
    let N : ℝ := (curvePairs D σ θ μ m A C X P).ncard
    have base : 1≤X^ε := Real.one_le_rpow one hε.le
    have factor : 0≤X^ε := zero_le_one.trans base
    by_cases van : d 0=0 ∨ d 1=0
    · have small : N≤H := by
        rcases van with v | v
        · exact (show N≤5 by dsimp [N]; exact_mod_cast (left P lo D d poly mix v).2).trans
            ((le_max_left 5 (R:ℝ)).trans (le_max_right ..))
        · exact (show N≤R by dsimp [N]; exact_mod_cast (right A C X P D d mix v).2).trans
            ((le_max_right 5 (R:ℝ)).trans (le_max_right ..))
      have scaled : N≤H*X^ε := small.trans (le_mul_of_one_le_right Hpos.le base)
      exact ⟨fun _ => small,fun _ => Or.inl scaled,fun _ => scaled⟩
    · push Not at van
      have unit := estimates P lo hi K D d poly roots dim mix cap
        (Nat.pos_of_ne_zero van.1) (Nat.pos_of_ne_zero van.2)
      refine ⟨fun h => (h.elim van.1 van.2).elim,fun h => ?_,?_⟩
      · rcases unit h with ordinary | ⟨pole,degrees,exceptional⟩
        · exact Or.inl (ordinary.trans (mul_le_mul_of_nonneg_right HB factor))
        · have ppos := (zero_lt_one.trans_le one).trans_le lo
          exact Or.inr ⟨pole,degrees,exceptional.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right HB
            (Real.rpow_nonneg (mul_nonneg (zero_le_one.trans one) (Real.rpow_nonneg ppos.le _)) _)) factor)⟩
      · intro small
        exact (subSix P lo hi D d poly roots mix (Nat.pos_of_ne_zero van.1) (Nat.pos_of_ne_zero van.2) small).trans
          (mul_le_mul_of_nonneg_right ((le_max_right B U).trans (le_max_left ..)) factor)
  · refine ⟨1,zero_lt_one,Filter.Eventually.of_forall fun X P _ _ K _ _ D d poly => ?_⟩
    have deg := D.quintic.1
    rw [poly] at deg
    omega

/-- The global union of inputs on the single-pole (1,4) curves, before
choosing a dyadic prime segment or a branch of the counting tree. -/
def exceptionalCurveInputs (f : IntPoly) (θ : 𝓞 L) (σ : Fin 5 ≃ (L →ₐ[ℚ] ℂ))
    (μ m : ℕ) (A C X : ℝ) : Set ℕ :=
    {n : ℕ | ∃ (P : ℝ) (p : ℕ) (K : Type) (_ : Field K)
        (_ : Algebra ℂ K) (D : Branch K) (d : ℕ → ℕ),
        X ≤ P ∧ P ≤ X^(5/2 : ℝ) ∧ D.f = f ∧ D.θ = (fun i => σ i (θ : L)) ∧
        Algebra.trdeg ℂ K = 1 ∧ MixedDegrees D 1 d ∧ d 0 = 1 ∧ d 1 = 4 ∧
        uniqueInfinity D ∧ (n,p) ∈ curvePairs D σ θ μ m A C X P}

/-- Finiteness follows from the actual input interval in curvePairs,
independently of the power-saving bound on this union. -/
theorem exceptionalCurveInputsFinite (f : IntPoly) (θ : 𝓞 L) (σ : Fin 5 ≃ (L →ₐ[ℚ] ℂ))
    (μ m : ℕ) (A C X : ℝ) : (exceptionalCurveInputs f θ σ μ m A C X).Finite := by
  apply (Set.finite_Iic ⌊2*A*X⌋₊).subset
  rintro n ⟨P,p,K,_,_,D,d,_,_,_,_,_,_,_,_,_,pair⟩
  exact Nat.le_floor pair.2.1

/-- Union over all exceptional (1,4) curves with a single pole, before the determinant
tree. The uniform estimate counts distinct inputs over the whole union. -/
theorem degreeSixExceptionalInputs (f : IntPoly) (θ : 𝓞 L) (hθ : RootModel f θ)
    (σ : Fin 5 ≃ (L →ₐ[ℚ] ℂ)) (μ m : ℕ) (hμ : 0 < μ) (_hm : 0 < m)
    (A C : ℝ) (hA : 1 ≤ A) (_hC : 0 < C) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℝ in atTop,
      let exceptional := exceptionalCurveInputs f θ σ μ m A C X
      (exceptional.ncard : ℝ) ≤ B * X^(1/6 : ℝ) := by
  have distinct : Function.Injective (fun i => σ i (θ:L)) := by
    intro i j eqn
    apply σ.injective
    apply AlgHom.ext_of_fieldAdjoin_eq_top hθ.2.2
    exact Set.eqOn_singleton.mpr eqn
  obtain ⟨B,pos,all⟩ := sexticCriticalInputCount (fun i => σ i (θ:L)) distinct A (zero_le_one.trans hA)
  refine ⟨B,pos,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with X one
  let S := {n : ℕ | (n:ℝ)≤2*A*X ∧ sexticCriticalInput (fun i => σ i (θ:L)) n}
  have fin : S.Finite := (Set.finite_Iic ⌊2*A*X⌋₊).subset (fun _ h => Nat.le_floor h.1)
  have sub : exceptionalCurveInputs f θ σ μ m A C X⊆S := by
    rintro n ⟨P,p,K,_,_,D,d,_,_,poly,roots,_,mixed,linear,quartic,pole,pair⟩
    exact ⟨pair.2.1,curveExceptionalCriticalInput f θ hθ σ D d poly roots mixed linear quartic pole μ m hμ A C X P n p pair⟩
  exact (Nat.cast_le.mpr (Set.ncard_le_ncard sub fin)).trans (all X one)

end
end SquareFreeQuintic
