/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Parametrization.CurveIntegralRows

/-! The homogeneous graph, its arithmetic witnesses and their common height bound. -/

@[expose] public section
namespace SquareFreeQuintic
open OAI.QuarticPowerFree MvPolynomial
open scoped NumberField
noncomputable section

/-- The two projective blocks in integral basis coordinates. -/
structure CurveParameterForms (a b : ℕ) where
  left : Fin 5 → MvPolynomial (Fin 2) ℂ
  right : Fin 5 → MvPolynomial (Fin 2) ℂ
  left_degree : ∀ i,(left i).IsHomogeneous a
  right_degree : ∀ i,(right i).IsHomogeneous b
  left_free : ∀ z : Fin 2 → ℂ,z≠0 → ∃ i,eval z (left i)≠0
  right_free : ∀ z : Fin 2 → ℂ,z≠0 → ∃ i,eval z (right i)≠0

/-- All complex projective points of the original branch occur on the two
parameter blocks in the fixed integral basis coordinates. -/
def curveFormsCover {K L : Type} [Field K] [Algebra ℂ K] [Field L] [NumberField L]
    (T : IntegralEmbeddingChart L 5) (D : Branch K) {a b : ℕ} (F : CurveParameterForms a b) : Prop :=
  ∀ x y : Fin 5 → ℂ,onBranch D x y → ∃ (z : Fin 2 → ℂ) (l r : ℂ),z≠0 ∧ l≠0 ∧ r≠0 ∧
    (∀ k,T.A⁻¹.mulVec x k=l*eval z (F.left k)) ∧ (∀ k,T.A⁻¹.mulVec y k=r*eval z (F.right k))

/-- One choice of witnesses for an original ordered pair on that graph. -/
structure CurveParameterRow {L : Type} [Field L] [NumberField L] (T : IntegralEmbeddingChart L 5)
    (θ : 𝓞 L) (μ m : ℕ) {a b : ℕ} (F : CurveParameterForms a b) (H : ℝ) (u : ℕ × ℕ) where
  α : 𝓞 L
  β : 𝓞 L
  s : ℤ
  t : ℤ
  cA : ℂ
  cB : ℂ
  primitive : IsCoprime s t
  scaleA : cA≠0
  scaleB : cB≠0
  incidence : α^2*β=(μ:𝓞 L)*((u.1:𝓞 L)-θ)
  normA : (Algebra.norm ℤ α).natAbs=u.2*m
  parameter_bound : |(s:ℝ)|≤H ∧ |(t:ℝ)|≤H
  coord_bound : ∀ i,|(T.coord α i:ℝ)|≤H ∧ |(T.coord β i:ℝ)|≤H
  left : ∀ i,(T.coord α i:ℂ)=cA*eval ![(s:ℂ),(t:ℂ)] (F.left i)
  right : ∀ i,(T.coord β i:ℂ)=cB*eval ![(s:ℂ),(t:ℂ)] (F.right i)

/-- The height of the actual rows in the two integral blocks; E is fixed
before the curves and windows. -/
def curveParameterHeight (E C X P : ℝ) : ℝ :=
  max 1 (max (E*(C*P^(1/5:ℝ))) (E*(C*(X*P^(-2/5:ℝ)))))

/-- A row chosen inside the original two coordinate boxes, retaining the
smaller cofactor height needed for the exceptional single-pole count. -/
def CurveRowsInWindow {L : Type} [Field L] [NumberField L] {K : Type} [Field K] [Algebra ℂ K]
    (T : IntegralEmbeddingChart L 5) (D : Branch K) (σ : Fin 5 ≃ (L →ₐ[ℚ] ℂ)) (θ : 𝓞 L) (μ m : ℕ)
    {a b : ℕ} (F : CurveParameterForms a b) (E C X P : ℝ) (S : Set (ℕ × ℕ)) : Prop :=
  ∀ w∈S, ∃ row : CurveParameterRow T θ μ m F (curveParameterHeight E C X P) w,
    onBranch D (fun i => σ i (row.α:L)) (fun i => σ i (row.β:L)) ∧
    ∀ i, |(T.coord row.α i:ℝ)|≤E*(C*P^(1/5:ℝ)) ∧ |(T.coord row.β i:ℝ)|≤E*(C*(X*P^(-2/5:ℝ)))

/-- The original curvePairs supply all the inputs for the two
integral interpolations, with exactly the two mixed degrees. -/
theorem curveOriginalGraph {L : Type} [Field L] [NumberField L] (σ : Fin 5 ≃ (L →ₐ[ℚ] ℂ)) :
    ∃ (T : IntegralEmbeddingChart L 5) (E : ℝ),1≤E ∧ (∀ i x,T.σ i x=σ i x) ∧
    ∀ {K : Type} [Field K] [Algebra ℂ K] (D : Branch K) (d : ℕ → ℕ), MixedDegrees D 1 d →
      (d 0=1 ∨ d 1=1) → ∃ F : CurveParameterForms (d 0) (d 1),curveFormsCover T D F ∧
        ∀ (θ : 𝓞 L) (μ m : ℕ) (A C X P : ℝ),0≤C → 0≤X → 0≤P →
        CurveRowsInWindow T D σ θ μ m F E C X P (curvePairs D σ θ μ m A C X P) := by
  obtain ⟨T,E,one,ord,rows⟩ := curveOriginalParameterRows σ
  refine ⟨T,E,one,ord,?_⟩
  intro K _ _ D d mixed linear
  obtain ⟨side,degree⟩ : ∃ side : Bool,(if side then d 1 else d 0)=1 := by
    rcases linear with l|r
    · exact ⟨false,l⟩
    · exact ⟨true,r⟩
  obtain ⟨i,j,e,c,b,F,_,axes,hom,free,points,actual⟩ := rows D d mixed side degree
  let G (k) := C (c k)*X (0 : Fin 2)+MvPolynomial.C (b k)*MvPolynomial.X 1
  have hG (k) : (G k).IsHomogeneous 1 := ((isHomogeneous_X ℂ (0 : Fin 2)).C_mul _).add ((isHomogeneous_X ℂ (1 : Fin 2)).C_mul _)
  have value (z : Fin 2 → ℂ) (k) : eval z (G k)=c k*z 0+b k*z 1 := by simp [G]
  have gFree (z : Fin 2 → ℂ) (live : z≠0) : ∃ k,eval z (G k)≠0 := by
    by_contra! zero
    have s := zero i
    have t := zero j
    simp only [value,axes.1,axes.2.1,axes.2.2.1,axes.2.2.2,one_mul,zero_mul,add_zero,zero_add] at s t
    exact live (funext fun k => by fin_cases k <;> assumption)
  let system : CurveParameterForms (d 0) (d 1) := {
    left := if side then F else G
    right := if side then G else F
    left_degree := by cases side; exact (show d 0=1 from degree).symm ▸ hG; exact hom
    right_degree := by cases side; exact hom; exact (show d 1=1 from degree).symm ▸ hG
    left_free := by cases side <;> assumption
    right_free := by cases side <;> assumption }
  refine ⟨system,?_,?_⟩
  · intro x y pt
    let w := T.A⁻¹.mulVec (if side then y else x)
    obtain ⟨live,lin,a,na,eqn⟩ := points x y pt
    have nz : (![w i,w j] : Fin 2 → ℂ)≠0 := by
      intro bad
      rcases live with p|p
      · exact p (congrFun bad 0)
      · exact p (congrFun bad 1)
    refine ⟨![w i,w j],if side then a else 1,if side then 1 else a,nz,?_,?_,?_,?_⟩
    · cases side; exact one_ne_zero; exact na
    · cases side; exact na; exact one_ne_zero
    · cases side
      · intro k; change _=1*eval _ (G k); rw [one_mul,value]; exact lin k
      · exact eqn
    · cases side
      · exact eqn
      · intro k; change _=1*eval _ (G k); rw [one_mul,value]; exact lin k
  intro θ μ m A C X P hC hX hP u hu
  obtain ⟨α,β,s,t,g,inc,norm,pt,prim,ng,size,hs,ht,_,_,l,k,nk,r⟩ := actual θ μ m A C X P hC hX hP u hu
  let H := curveParameterHeight E C X P
  have leftH : E*(C*P^(1/5:ℝ))≤H := (le_max_left ..).trans (le_max_right ..)
  have rightH : E*(C*(X*P^(-2/5:ℝ)))≤H := (le_max_right ..).trans (le_max_right ..)
  have Hs : E*(C*(if side then X*P^(-2/5:ℝ) else P^(1/5:ℝ)))≤H := by cases side; exact leftH; exact rightH
  have rate : (g:ℂ)≠0 := by exact_mod_cast ng
  refine ⟨{ α:=α, β:=β, s:=s,t:=t,cA:=if side then k else (g:ℂ),cB:=if side then (g:ℂ) else k,
            primitive:=prim,scaleA:=by cases side <;> assumption,scaleB:=by cases side <;> assumption,
            incidence:=inc,normA:=norm,parameter_bound:=⟨hs.trans Hs,ht.trans Hs⟩,
            coord_bound:=fun i => ⟨((size i).1).trans leftH,((size i).2).trans rightH⟩,
            left:=?_,right:=?_ },pt,size⟩
  · cases side
    · exact fun i => by change _=(g:ℂ)*eval _ (G i); rw [value]; exact l i
    · exact r
  · cases side
    · exact r
    · exact fun i => by change _=(g:ℂ)*eval _ (G i); rw [value]; exact l i

end
end SquareFreeQuintic
