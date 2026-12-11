/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Trees.Charts.ChartIncidence
public import SquareFreeQuintic.Counting.Windows.Curves.WindowExceptionalPairs

/-! Reconstruction of the input on a zero-dimensional terminal piece. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Filter OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

/-- The scale cancels in the two distinct root coordinates. This formula
recovers the original time from the primitive affine chart itself. -/
theorem gridChartInputValue {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    (f : IntPoly) (θ : 𝓞 K) (model : RootModel f θ) (μ n : ℕ) (pos : 0<μ)
    (α β : 𝓞 K) (na : α≠0) (nb : β≠0) (inc : α^2*β=(μ:𝓞 K)*((n:𝓞 K)-θ))
    (vars : Fin 8 ≃ (Fin 4 ⊕ Fin 4)) (a b l r : Fin 5) (p : PrimitiveGridBlock × PrimitiveGridBlock)
    (ha : p.1.val a≠0) (hb : p.2.val b≠0) (s t : ℤ)
    (ra : ∀ i,s*p.1.val i=T.coord α (Equiv.swap 0 l i)) (rb : ∀ i,t*p.2.val i=T.coord β (Equiv.swap 0 r i)) :
    let A := gridChartForms a (vars.symm ∘ Sum.inl) (integralGridMatrix T l)
    let B := gridChartForms b (vars.symm ∘ Sum.inr) (integralGridMatrix T r)
    let P := fun i => eval (gridAffineRatios vars a b p) (A i^2*B i)
    let root := fun i => T.σ i (θ:K)
    P 1-P 0≠0 ∧ (n:ℂ)=root 0+(root 0-root 1)*P 0/(P 1-P 0) := by
  intro A B P root
  obtain ⟨_,h,nh,incidence⟩ := integralGridChartIncidence T θ μ n pos α β na nb inc vars a b l r p ha hb s t ra rb
  have eqn (i) : P i=h*((n:ℂ)-root i) := by simpa only [P,map_pow,map_mul] using incidence i
  have inj : Function.Injective root := gridConjugateRootsInjective T θ model
    (IntermediateField.normalClosure ℚ K ℂ).val.toRingHom
  have diff : P 1-P 0=h*(root 0-root 1) := by rw [eqn,eqn]; ring
  have nz := mul_ne_zero nh (sub_ne_zero.mpr (inj.ne (by decide : (0:Fin 5)≠1)))
  refine ⟨diff.trans_ne nz,?_⟩
  rw [diff,eqn]
  have cancel : (root 0-root 1)*(h*((n:ℂ)-root 0))/(h*(root 0-root 1))=(n:ℂ)-root 0 :=
    (div_eq_iff nz).mpr (by ring)
  rw [cancel]; ring

/-- Every original dyadic prime-square pair through a zero-dimensional
parent has the same monically normalized input. Its entire contribution
is at most six pairs, uniformly in the prime range, parent and grid. -/
theorem gridPointTerminalPairs (F : IntPoly) (hf : IrreducibleQuintic F) :
    ∀ᶠ X : ℝ in atTop, ∀ P : ℝ,X≤P → ∀ a₀ : ℕ,0<a₀ →
    ∀ {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
      (f : IntPoly) (θ : 𝓞 K) (_ : RootModel f θ) (μ : ℕ), 0<μ →
    ∀ (vars : Fin 8 ≃ (Fin 4 ⊕ Fin 4)) (a b l r : Fin 5)
      (I : Ideal (MvPolynomial (Fin 8) ℂ)) [I.IsPrime], affineDimension I=0 →
    ∀ S : Set (ℕ × ℕ), S⊆divisionPairs F X (fun p => P≤(p:ℝ) ∧ (p:ℝ)<2*P) →
    (∀ v∈S, ∃ (p : PrimitiveGridBlock × PrimitiveGridBlock) (α β : 𝓞 K) (s t : ℤ),
      (∀ g∈I,eval (gridAffineRatios vars a b p) g=0) ∧ p.1.val a≠0 ∧ p.2.val b≠0 ∧
      α≠0 ∧ β≠0 ∧ α^2*β=(μ:𝓞 K)*(((a₀*v.1:ℕ):𝓞 K)-θ) ∧
      (∀ k,s*p.1.val k=T.coord α (Equiv.swap 0 l k)) ∧ ∀ k,t*p.2.val k=T.coord β (Equiv.swap 0 r k)) →
      S.Finite ∧ S.ncard≤6 := by
  classical
  filter_upwards [windowPairsOverInputs F hf] with X many P hp a₀ ha K _ _ T f θ model μ pos vars a b l r I _ dim S subset rows
  rcases S.eq_empty_or_nonempty with rfl | ⟨v,hv⟩
  · simp
  obtain ⟨p,α,β,s,t,onI,ax,bx,na,nb,inc,left,right⟩ := rows v hv
  have ref := (gridChartInputValue T f θ model μ (a₀*v.1) pos α β na nb inc vars a b l r p ax bx s t left right).2
  let z := gridAffineRatios (F := ℂ) vars a b p
  have ker := zeroDim_eq_point I dim z onI
  obtain ⟨finite,count⟩ := many P hp a₀ ha {a₀*v.1} (Set.finite_singleton _)
  have incl : S ⊆ {u | u∈divisionPairs F X (fun k => P≤(k:ℝ) ∧ (k:ℝ)<2*P) ∧ a₀*u.1∈({a₀*v.1}:Set ℕ)} := by
    intro w hw
    obtain ⟨q,α',β',s',t',onQ,aq,bq,na',nb',inc',left',right'⟩ := rows w hw
    let z' := gridAffineRatios (F := ℂ) vars a b q
    have same : z'=z := by
      funext k
      have mem : MvPolynomial.X k-C (z k)∈I := by rw [ker]; change eval z _=0; simp
      have eqn := onQ _ mem
      simpa only [map_sub,eval_X,eval_C,sub_eq_zero] using eqn
    have chosen := (gridChartInputValue T f θ model μ (a₀*w.1) pos α' β' na' nb' inc' vars a b l r q aq bq s' t' left' right').2
    change gridAffineRatios (F := ℂ) vars a b q=gridAffineRatios vars a b p at same
    rw [same] at chosen
    exact ⟨subset hw,by exact_mod_cast chosen.trans ref.symm⟩
  exact ⟨finite.subset incl,(Set.ncard_le_ncard incl finite).trans (by simpa using count)⟩

end
end SquareFreeQuintic
