/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Curves.CurveShortClassRows
public import SquareFreeQuintic.Counting.Windows.Curves.CurveShortClassBudget
public import SquareFreeQuintic.Geometry.Curves.Poles.CurveMultiplePoles

/-! The good-class bound on the original ordered pairs. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Filter Module OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

/-- Original dyadic pairs admitting factors in a specified cell. All
conditions apply to the same witnesses for the incidence and norm. -/
def curvePairsInCell {K L : Type} [Field K] [Algebra ℂ K] [Field L] [NumberField L]
    (D : Branch K) (σ : Fin 5 ≃ (L →ₐ[ℚ] ℂ)) (θ : 𝓞 L) (μ m : ℕ) (A C X P : ℝ)
    (accept : ℕ → 𝓞 L → 𝓞 L → Prop) : Set (ℕ×ℕ) :=
  {w | A*X<(w.1:ℝ) ∧ (w.1:ℝ)≤2*A*X ∧ w.2.Prime ∧ P≤(w.2:ℝ) ∧ (w.2:ℝ)<2*P ∧
    ∃ (α β : 𝓞 L),α^2*β=(μ:𝓞 L)*((w.1:𝓞 L)-θ) ∧ (Algebra.norm ℤ α).natAbs=w.2*m ∧
    (∀ i,comparable C ‖σ i (α:L)‖ (P^(1/5:ℝ)) ∧ comparable C ‖σ i (β:L)‖ (X*P^(-2/5:ℝ))) ∧
    onBranch D (fun i => σ i (α:L)) (fun i => σ i (β:L)) ∧ accept w.1 α β}

/-- The original set of ordered pairs with the two factors required to lie
in the specified short coordinate boxes and in the same paired residue class.
The same witnesses satisfy the incidence, norm, branch and window conditions. -/
def curveShortCellPairs {K L : Type} [Field K] [Algebra ℂ K] [Field L] [NumberField L]
    (T : IntegralEmbeddingChart L 5) (D : Branch K) (σ : Fin 5 ≃ (L →ₐ[ℚ] ℂ))
    (θ : 𝓞 L) (μ m : ℕ) (A C X P : ℝ) (S : Finset ℕ) (base : PrimitiveGridBlock × PrimitiveGridBlock)
    (e f : Fin 5 ≃ Fin 5) (left right : Basis (Fin 5) ℤ (Fin 5 → ℤ)) (U V : ℝ) : Set (ℕ×ℕ) :=
  curvePairsInCell D σ θ μ m A C X P fun _ α β =>
    ∃ pt : PrimitiveGridBlock × PrimitiveGridBlock,pairedResidueClass S base pt ∧
      (∃ g : ℤ,g≠0 ∧ ∀ k,T.coord α (e k)=g*pt.1.val k) ∧
      (∃ h : ℤ,h≠0 ∧ ∀ k,T.coord β (f k)=h*pt.2.val k) ∧
      (∀ k,|(left.repr (T.coord α ∘ e) k:ℝ)|≤U) ∧ (∀ k,|(right.repr (T.coord β ∘ f) k:ℝ)|≤V)

/-- For bidegree `(1,b)`, one polynomial-height obstruction per curve works for all short
cells and coprime prime products `q`. If `q ≥ X^(min(U,V/b)+δ)`, each cell contains
`O(X^ε)` original pairs. -/
theorem curveShortCellBound {L : Type} [Field L] [NumberField L] (T : IntegralEmbeddingChart L 5)
    (f₀ : IntPoly) (degree : 3≤f₀.natDegree) (θ : 𝓞 L) (model : RootModel f₀ θ)
    (σ : Fin 5 ≃ (L →ₐ[ℚ] ℂ)) (ord : ∀ i x,T.σ i x=σ i x) (μ m M : ℕ) (hμ : 0 < μ) (hm : 0 < m)
    (A C K₀ ε δ : ℝ) (hA : 0≤A) (hC : 0≤C) (hK : 0≤K₀) (pos : 0<ε) (slack : 0<δ) :
    ∃ (B : ℝ) (N : ℕ),0 < B ∧ ∀ᶠ X : ℝ in atTop,∀ P : ℝ,X≤P → P≤X^(5/2:ℝ) →
      ∀ {K : Type} [Field K] [Algebra ℂ K] (D : Branch K) (d : ℕ → ℕ),
      D.f=f₀ → MixedDegrees D 1 d → d 0=1 → 0<d 1 → d 1≤M →
      ∃ bad : ℤ,bad≠0 ∧ |(bad:ℝ)|≤X^N ∧
      ∀ (S : Finset ℕ), (∀ p∈S,p.Prime) → let q := ∏ p∈S,p
      IsCoprime (q:ℤ) bad → ∀ (U V : ℝ),0≤U → U≤1 → 0≤V → X^(min U (V/(d 1))+δ)≤(q:ℝ) →
      ∀ (base : PrimitiveGridBlock × PrimitiveGridBlock) (e f : Fin 5 ≃ Fin 5)
        (left right : Basis (Fin 5) ℤ (Fin 5 → ℤ)),
      ((curveShortCellPairs T D σ θ μ m A C X P S base e f left right (K₀*X^U) (K₀*X^V)).ncard:ℝ)≤B*X^ε := by
  classical
  obtain ⟨E,oneE,coord⟩ := T.coordinates_bound
  have epos := zero_le_one.trans oneE
  obtain ⟨ℓ,C₀,ann,_,ceq,_,cert⟩ := curvePairBoundOrDivisorCertificateOfRows T f₀ degree θ model σ ord μ m hμ hm A C hA
  obtain ⟨G,gp,multi⟩ := curveGeometricCertificateCount f₀ θ model σ μ m M hμ hm A C ε hA hC pos T E epos ord ℓ C₀
  obtain ⟨n,pn,threshold⟩ := curveShortClassThreshold M K₀ δ hK slack
  obtain ⟨u,heights⟩ := curveDivisorHeightEstimates M E C epos hC C₀
  have tags := curveSinglePoleSliceBudget T θ μ m ℓ C₀ M E C epos hC ε pos
  let B := max (max (5*(2*(M:ℝ)+1)) G) (n:ℝ)
  have bg : G≤B := (le_max_right ..).trans (le_max_left ..)
  refine ⟨B,3*u+1,gp.trans_le bg,?_⟩
  filter_upwards [cert,multi,threshold,heights,tags,eventually_ge_atTop (2:ℝ)] with X cert multi threshold heights tags two
    P lo hi K _ _ D d eqn mixed linear hb cap
  let b := d 1
  let H := curveParameterHeight E C X P
  let W := curvePairs D σ θ μ m A C X P
  obtain ⟨F,rows⟩ := curveShortClassRows T D d mixed linear
  have one : 1≤X := by linarith
  have xp := zero_le_one.trans one
  have scale := Real.rpow_nonneg xp ε
  have coords (α β : 𝓞 L) (height : ∀ i,comparable C ‖σ i (α:L)‖ (P^(1/5:ℝ)) ∧ comparable C ‖σ i (β:L)‖ (X*P^(-2/5:ℝ))) :
      ∀ i,|(T.coord α i:ℝ)|≤H ∧ |(T.coord β i:ℝ)|≤H := by
    have pp := xp.trans lo
    intro i
    exact ⟨(coord α _ (by positivity) (fun k => ord k α ▸ (height k).1.2) i).trans ((le_max_left ..).trans (le_max_right ..)),
      (coord β _ (by positivity) (fun k => ord k β ▸ (height k).2.2) i).trans ((le_max_right ..).trans (le_max_right ..))⟩
  have actual (w) (hw : w∈W) : Nonempty (CurveParameterRow T θ μ m F H w) := by
    obtain ⟨_,_,_,_,_,α,β,inc,norm,ht,pt⟩ := hw
    exact ⟨(rows θ μ m w α β H inc norm (by simpa only [ord] using pt) (coords α β ht)).choose⟩
  have sub (S base e f left right U V) : curveShortCellPairs T D σ θ μ m A C X P S base e f left right U V ⊆ W := by
    rintro w ⟨l,h,p,s,t,α,β,inc,norm,ht,pt,_⟩
    exact ⟨l,h,p,s,t,α,β,inc,norm,ht,pt⟩
  suffices result : (W.ncard:ℝ)≤B*X^ε ∨
      ∃ (bad : ℤ) (c : ℕ),bad≠0 ∧ |(bad:ℝ)|≤X^(3*u+1) ∧ (c:ℝ)≤X^ε ∧
        ∀ (S : Finset ℕ), (∀ p∈S,p.Prime) → let q := ∏ p∈S,p
        IsCoprime (q:ℤ) bad → ∀ (U V : ℝ),0≤U → U≤1 → 0≤V → X^(min U (V/b)+δ)≤(q:ℝ) →
        ∀ base e f left right,(curveShortCellPairs T D σ θ μ m A C X P S base e f left right (K₀*X^U) (K₀*X^V)).ncard≤c*n by
    rcases result with few|⟨bad,c,live,height,small,count⟩
    · refine ⟨1,one_ne_zero,by simpa using one_le_pow₀ one (n := 3*u+1),?_⟩
      intro S _ q _ U V _ _ _ _ base e f left right
      exact (Nat.cast_le.mpr (Set.ncard_le_ncard (sub ..) (curvePairsFinite ..))).trans few
    · refine ⟨bad,live,height,?_⟩
      intro S prime q good U V hu upper hv product base e f left right
      calc
        _ ≤ ((c*n:ℕ):ℝ) := by exact_mod_cast count S prime good U V hu upper hv product base e f left right
        _ ≤ B*X^ε := by rw [Nat.cast_mul,mul_comm]; exact mul_le_mul (le_max_right ..) small (Nat.cast_nonneg _) (gp.trans_le bg).le
  rcases cert P lo D eqn F H (by decide) hb (le_max_left ..) actual with small|cert
  · left
    have bound : (W.ncard:ℝ)≤5*(2*(M:ℝ)+1) := by exact_mod_cast small.trans (show 5*(2*max 1 (d 1)+1)≤5*(2*M+1) by omega)
    exact bound.trans (((le_max_left ..).trans (le_max_left ..)).trans
      (le_mul_of_one_le_right (gp.trans_le bg).le (Real.one_le_rpow one pos.le)))
  rcases W.eq_empty_or_nonempty with dead|⟨w,mem⟩
  · exact Or.inl (by rw [dead,Set.ncard_empty,Nat.cast_zero]; exact mul_nonneg (gp.trans_le bg).le scale)
  have mpos : 1≤M := by omega
  rcases curvePoleCertificates T θ μ m ℓ C₀ F H (actual w mem).some cert with several|single
  · exact Or.inl ((multi P lo hi D eqn F mpos cap actual several).trans (mul_le_mul_of_nonneg_right bg scale))
  have slices := tags P lo hi F mpos cap (curveSinglePoleSlices T θ μ m ℓ C₀ F H ann ceq (by omega) single)
  obtain ⟨bad,c,nz,bound,cost,count⟩ := curveShortClassCount T θ μ m hμ hm ℓ C₀ F hb H _ cert slices
  obtain ⟨bm,high,_⟩ := heights P lo hi 1 b mpos cap
  have height : |(bad:ℝ)|≤X^(3*u+1) := by
    calc
      _ ≤ _ := bound
      _ ≤ X*(X^u)^2*X^u := by
        apply mul_le_mul _ bm (by unfold curveDivisorHeightBound integralKernelHeight; positivity) (by positivity)
        apply mul_le_mul two _ (sq_nonneg _) xp
        exact pow_le_pow_left₀ (by unfold integralKernelHeight; positivity) ((le_max_left ..).trans high) _
      _ = _ := by rw [show 3*u+1=u*2+u+1 by omega,pow_succ X (u*2+u),pow_add X (u*2) u,pow_mul X u 2]; ring
  refine Or.inr ⟨bad,c,nz,height,cost,?_⟩
  intro S prime q good U V hu upper hv product base e f left right
  let cell := curveShortCellPairs T D σ θ μ m A C X P S base e f left right (K₀*X^U) (K₀*X^V)
  let := ((curvePairsFinite ..).subset (sub S base e f left right (K₀*X^U) (K₀*X^V))).fintype
  have pick (i : cell) := i.property.2.2.2.2.2
  choose α β inc norm ht pt pts same aOrig _ xbound ybound using pick
  choose row ra rb using fun i : cell => rows θ μ m i.val (α i) (β i) H (inc i) (norm i) (by simpa only [ord] using pt i) (coords _ _ (ht i))
  have cut := threshold b hb cap U V hu upper hv q product
  have size := count S prime good n pn _ _ cut (fun i : cell => i.val) Subtype.val_injective row base pts same e f left right
    (fun i => ra i ▸ aOrig i) (fun i => ra i ▸ xbound i) (fun i => rb i ▸ ybound i)
  simpa only [Set.fintypeCard_eq_ncard] using size

end
end SquareFreeQuintic
