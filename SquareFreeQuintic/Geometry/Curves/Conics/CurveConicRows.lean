/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Conics.CurveConicChange
public import SquareFreeQuintic.Geometry.Curves.Conics.CurveConicSamples
public import SquareFreeQuintic.Geometry.Curves.Divisors.CurveOriginalDivisor

/-! Bounded primitive parameters for the original integral pairs. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Matrix MvPolynomial OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

/-- If a quadratic left projection has at most four sampled directions there are
at most twenty original pairs. Otherwise one common frame supplies primitive
parameters of height at most 36 H⁶ for every original pair. The chart and
height constant are fixed before the window and the moving branch. -/
theorem curveConicOriginalRows {L : Type} [Field L] [NumberField L]
    (f : IntPoly) (θ : 𝓞 L) (model : RootModel f θ) (σ : Fin 5 ≃ (L →ₐ[ℚ] ℂ))
    (μ m : ℕ) (hμ : 0 < μ) (hm : 0 < m) (A C : ℝ) (hA : 0≤A) (hC : 0≤C) :
    ∃ (T : IntegralEmbeddingChart L 5) (E : ℝ),1≤E ∧ (∀ i x,T.σ i x=σ i x) ∧
      ∀ᶠ X : ℝ in atTop,∀ P : ℝ,X≤P →
      ∀ {K : Type} [Field K] [Algebra ℂ K] (D : Branch K),D.f=f → Algebra.trdeg ℂ K=1 →
      ∀ d : ℕ → ℕ,MixedDegrees D 1 d → d 0=2 → d 1≤3 →
      let S := curvePairs D σ θ μ m A C X P
      S.ncard≤20 ∨ ∃ F : CurveParameterForms 2 (d 1),curveFormsCover T D F ∧
        ∀ u∈S,Nonempty (CurveParameterRow T θ μ m F (36*(curveParameterHeight E C X P)^6) u) := by
  classical
  obtain ⟨T,ord⟩ := curveOrderedIntegralChart σ
  obtain ⟨E,one,coord⟩ := T.coordinates_bound
  refine ⟨T,E,one,ord,?_⟩
  filter_upwards [curveFiniteLeftDirections f θ model σ μ m hμ hm A C hA,eventually_ge_atTop (0:ℝ)] with X few hX P lo K _ _ D hf rank d mixed two small
  let S := curvePairs D σ θ μ m A C X P
  let H := curveParameterHeight E C X P
  have oneH : 1≤H := le_max_left ..
  let := (curvePairsFinite D σ θ μ m A C X P).fintype
  obtain ⟨e,p,q,_,left,right⟩ := curveQuadraticBlocks D rank d mixed two small
  have inputs (u : S) := u.property.2.2.2.2.2
  choose α β inc norm height pt using inputs
  choose z l r live nl nr lx ry using fun u : S => curveConicGraph D rank d mixed two small e p q left right _ _ (pt u)
  rcases curveConicFiveSamples z live with ⟨pick,sep⟩ | ⟨k,v,hk,covers⟩
  · right
    let sample (i : Fin 5) := z (pick i)
    let N := curveConicFrame sample
    obtain ⟨F,cover,values⟩ := curveConicChangedForms T D rank d mixed two small e p q left right N (curveConicFrameUnit sample sep)
    refine ⟨F,cover,?_⟩
    have unit : IsUnit T.A⁻¹.det := by rw [det_nonsing_inv,Ring.inverse_eq_inv']; exact T.det_ne_zero.isUnit.inv
    obtain ⟨axes,M,det,plane⟩ := curveConicPlaneAxes p (curveConicCompleteSeries D rank d mixed two small e p left) T.A⁻¹ unit
    have raw (a : 𝓞 L) : (fun i => (T.coord a i:ℂ))=T.A⁻¹.mulVec (fun i => σ i (a:L)) := by
      simpa only [ord] using (T.inverse_coordinates a).symm
    have leftRow (u : S) : (fun i => (T.coord (α u) i:ℂ))=l u •
        T.A⁻¹.mulVec (fun i => eval (z u) ((p i).homogenize 2)) := by
      rw [raw,←mulVec_smul]
      exact congrArg T.A⁻¹.mulVec (funext (lx u))
    have rightRow (u : S) : (fun i => (T.coord (β u) i:ℂ))=r u •
        T.A⁻¹.mulVec (fun i => eval (z u) ((q i).homogenize (d 1))) := by
      rw [raw,←mulVec_smul]
      exact congrArg T.A⁻¹.mulVec (funext (ry u))
    let proj (u : S) (j : Fin 3) := T.coord (α u) (axes j)
    have projected (u : S) : (fun i => (proj u i:ℂ))=l u • M.mulVec (curveConicVeronese (z u)) := by
      funext j
      exact (congrFun (leftRow u) (axes j)).trans (congrArg (l u * ·) (plane (z u) j))
    have bounds (u : S) (j : Fin 5) : |(T.coord (α u) j:ℝ)|≤H ∧ |(T.coord (β u) j:ℝ)|≤H := by
      have hP : 0≤P := hX.trans lo
      refine ⟨(coord _ _ (by positivity) (fun i => ord i (α u) ▸ (height u i).1.2) j).trans
        ((le_max_left ..).trans (le_max_right ..)),?_⟩
      exact (coord _ _ (by positivity) (fun i => ord i (β u) ▸ (height u i).2.2) j).trans
        ((le_max_right ..).trans (le_max_right ..))
    intro w hw
    let u : S := ⟨w,hw⟩
    obtain ⟨s,t,c,cop,nc,sc,bs,bt⟩ := curveConicIntegralParameter M det sample sep
      (proj ∘ pick) (proj u) (z u) (live u) (l ∘ pick) (l u) (fun i => nl (pick i)) (nl u)
      (fun i => projected (pick i)) (projected u) H (fun i j => (bounds (pick i) (axes j)).1) (fun j => (bounds u (axes j)).1)
    have grow : H≤36*H^6 := by
      calc
        H = H*1 := (mul_one _).symm
        _ ≤ H*H^5 := mul_le_mul_of_nonneg_left (one_le_pow₀ oneH) (zero_le_one.trans oneH)
        _ ≤ 36*H^6 := by nlinarith [pow_nonneg (zero_le_one.trans oneH) 6]
    refine ⟨⟨α u,β u,s,t,l u/c^2,r u/c^(d 1),cop,div_ne_zero (nl u) (pow_ne_zero _ nc),
      div_ne_zero (nr u) (pow_ne_zero _ nc),inc u,norm u,⟨bs,bt⟩,
      fun i => ⟨((bounds u i).1).trans grow,((bounds u i).2).trans grow⟩,?_,?_⟩⟩
    · intro i
      rw [sc,(F.left_degree i).eval_smul]
      have vals := leftRow u
      rw [←(values (z u)).1] at vals
      change _=l u/c^2*(c^2*_)
      rw [←mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ nc)]
      exact congrFun vals i
    · intro i
      rw [sc,(F.right_degree i).eval_smul]
      have vals := rightRow u
      rw [←(values (z u)).2] at vals
      change _=r u/c^(d 1)*(c^(d 1)*_)
      rw [←mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ nc)]
      exact congrFun vals i
  · left
    let dirs (j : Fin k) (i : Fin 5) := eval (v j) ((p i).homogenize 2)
    have bound := few P lo D hf k dirs S (Set.Subset.rfl)
    refine (bound ?_).2.trans (by omega)
    intro w hw
    let u : S := ⟨w,hw⟩
    obtain ⟨j,c,nc,same⟩ := covers u
    have na : α u≠0 := by
      intro dead
      exact (Nat.mul_ne_zero hw.2.2.1.ne_zero hm.ne') (by simpa [dead] using (norm u).symm)
    refine ⟨j,α u,l u*c^2,na,mul_ne_zero (nl u) (pow_ne_zero _ nc),norm u,fun i => ?_⟩
    rw [lx u i,same,(left.2.2.2.1 i).eval_smul]
    rw [mul_assoc]


/-- For a curve with left degree `2` and right degree `1`, `2` or `3`, either the
pair count is bounded or the integral parameter rows admit a divisor certificate. -/
theorem curveConicOriginalDivisor {L : Type} [Field L] [NumberField L]
    (f : IntPoly) (degree : 3≤f.natDegree) (θ : 𝓞 L) (model : RootModel f θ) (σ : Fin 5 ≃ (L →ₐ[ℚ] ℂ))
    (μ m : ℕ) (hμ : 0 < μ) (hm : 0 < m) (A C : ℝ) (hA : 0≤A) (hC : 0≤C) :
    ∃ (T : IntegralEmbeddingChart L 5) (E : ℝ) (ℓ : 𝓞 L →ₗ[ℤ] ℤ) (C₀ : ℤ),
      1≤E ∧ (∀ i x,T.σ i x=σ i x) ∧ ℓ 1=0 ∧ ℓ θ≠0 ∧ C₀= -((μ:ℤ)*ℓ θ) ∧ C₀≠0 ∧
      ∀ᶠ X : ℝ in atTop,∀ P : ℝ,X≤P →
      ∀ {K : Type} [Field K] [Algebra ℂ K] (D : Branch K),D.f=f → Algebra.trdeg ℂ K=1 →
      ∀ d : ℕ → ℕ,MixedDegrees D 1 d → d 0=2 → 0 < d 1 → d 1≤3 →
      let S := curvePairs D σ θ μ m A C X P
      let H := 36*(curveParameterHeight E C X P)^6
      S.ncard≤5*(2*max 2 (d 1)+1) ∨ ∃ F : CurveParameterForms 2 (d 1),curveFormsCover T D F ∧
        (∀ u∈S,Nonempty (CurveParameterRow T θ μ m F H u)) ∧ CurveDivisorCertificate T θ μ m ℓ C₀ F H := by
  obtain ⟨T,E,hE,ord,points⟩ := curveConicOriginalRows f θ model σ μ m hμ hm A C hA hC
  obtain ⟨ℓ,C₀,ann,nt,eqn,nz,cert⟩ := curvePairBoundOrDivisorCertificateOfRows T f degree θ model σ ord μ m hμ hm A C hA
  refine ⟨T,E,ℓ,C₀,hE,ord,ann,nt,eqn,nz,?_⟩
  filter_upwards [points,cert] with X rows integral P lo K _ _ D hf rank d mixed two pos small
  rcases rows P lo D hf rank d mixed two small with few | ⟨F,cover,all⟩
  · exact Or.inl (few.trans (by omega))
  have one : 1≤curveParameterHeight E C X P := le_max_left ..
  rcases integral P lo D hf F _ (by decide) pos (by linarith [one_le_pow₀ one (n := 6)]) all with few | good
  · exact Or.inl few
  · exact Or.inr ⟨F,cover,all,good⟩

end
end SquareFreeQuintic
