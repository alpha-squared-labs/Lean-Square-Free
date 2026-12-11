/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Vertices.CubicVertexArc
public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Vertices.CubicCofactorArc
public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Rulings.CubicConeTangent
public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Rulings.CubicScrollTangent
public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Vertices.CubicExceptionalDirection
import Mathlib.Tactic

/-! The original right projection restricted to a vertex blowup. -/

@[expose] public section
namespace SquareFreeQuintic
open Polynomial
noncomputable section
local notation "E" => RatFunc ℂ
local notation "F" => RatFunc (RatFunc ℂ)
variable {K : Type} [Field K] [Algebra ℂ K]

private theorem coefficientsNonzero {x : Fin 5 → K} {p : Fin 5}
    (U : Module.Basis (Fin 2) ℂ (cubicVertexTangent x p))
    (live : ∀ i ≠ p,∃ v : cubicVertexTangent x p,v.val.val i≠0)
    (i : Fin 5) (ip : i≠p) : (U 0).val.val i≠0 ∨ (U 1).val.val i≠0 := by
  by_contra! empty
  obtain ⟨v,hv⟩ := live i ip
  have eqn := congrArg (fun z : cubicVertexTangent x p => z.val.val i) (U.sum_repr v)
  rw [Fin.sum_univ_two] at eqn
  change (U.repr v 0)*(U 0).val.val i+(U.repr v 1)*(U 1).val.val i=v.val.val i at eqn
  apply hv
  simpa only [empty.1,empty.2,mul_zero,add_zero] using eqn.symm

set_option maxHeartbeats 600000 in
private theorem threeMinors {x : Fin 5 → K} {p : Fin 5}
    (U : Module.Basis (Fin 2) ℂ (cubicVertexTangent x p))
    (inj : ∀ q : Fin 5,q≠p →
      Function.Injective (fun v : cubicVertexTangent x p => fun i : {i : Fin 5 // i≠p ∧ i≠q} => v.val.val i))
    (live : ∀ i ≠ p,∃ v : cubicVertexTangent x p,v.val.val i≠0) :
    let a (i : Fin 5) := (U 0).val.val i
    let b (i : Fin 5) := (U 1).val.val i
    ∀ i j k : Fin 5,i≠p → j≠p → k≠p → i≠j → i≠k → j≠k →
      a i*b j-b i*a j≠0 ∨ a i*b k-b i*a k≠0 ∨ a j*b k-b j*a k≠0 := by
  intro a b i j k ip jp kp ij ik jk
  let used : Finset (Fin 5) := {p,i,j,k}
  have pnew : p∉({i,j,k} : Finset (Fin 5)) := by simp [ip.symm,jp.symm,kp.symm]
  have inew : i∉({j,k} : Finset (Fin 5)) := by simp [ij,ik]
  have jnew : j∉({k} : Finset (Fin 5)) := by simp [jk]
  have usedCard : used.card=4 := by
    unfold used
    rw [Finset.card_insert_of_notMem pnew,Finset.card_insert_of_notMem inew,
      Finset.card_insert_of_notMem jnew,Finset.card_singleton]
  let rest := Finset.univ \ used
  have restCard : rest.card=1 := by
    rw [show rest=Finset.univ \ used from rfl,Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ,Fintype.card_fin,usedCard]
  obtain ⟨q,hq⟩ := Finset.card_eq_one.mp restCard
  have qno : q∉used := (Finset.mem_sdiff.mp (show q∈rest by rw [hq]; simp)).2
  have qp : q≠p := fun eq => qno (by simp [used,eq])
  have cover (l : Fin 5) (lp : l≠p) (lq : l≠q) : l=i ∨ l=j ∨ l=k := by
    by_contra! hl
    have restMem : l∈rest := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,by simp [used,lp,hl.1,hl.2.1,hl.2.2]⟩
    exact lq (Finset.mem_singleton.mp (hq ▸ restMem))
  by_contra! dep
  let z : cubicVertexTangent x p := b i • U 0+(-a i) • U 1
  have zero : z=0 := by
    apply inj q qp
    funext l
    change b i*a l.val+(-a i)*b l.val=0
    rcases cover l.val l.property.1 l.property.2 with h|h|h
    · rw [h]; ring
    · rw [h]; linear_combination -dep.1
    · rw [h]; linear_combination -dep.2.1
  have bzero : b i=0 := by
    have h := congrArg (fun z : cubicVertexTangent x p => U.repr z 0) zero
    simpa [z,Finsupp.smul_apply,Finsupp.single_apply] using h
  have azero : a i=0 := by
    have h := congrArg (fun z : cubicVertexTangent x p => U.repr z 1) zero
    simpa [z,Finsupp.smul_apply,Finsupp.single_apply] using h
  exact (coefficientsNonzero U live i ip).elim (fun na => na azero) (fun nb => nb bzero)

private theorem linearResidueNonzero {a b : ℂ} (nonzero : a≠0 ∨ b≠0) :
    algebraMap ℂ E a+algebraMap ℂ E b*RatFunc.X≠0 := by
  intro h
  let f : ℂ[X] →ₐ[ℂ] E := Polynomial.aeval (RatFunc.X:E)
  have val : f (C a+C b*X)=f 0 := by simpa only [f,map_add,map_mul,map_zero,aeval_C,aeval_X] using h
  have z := (transcendental_iff_injective.mp (RatFunc.transcendental_X (K := ℂ))) val
  have ha := congrArg (fun P : ℂ[X] => P.coeff 0) z
  have hb := congrArg (fun P : ℂ[X] => P.coeff 1) z
  have a₀ : a=0 := by
    simpa only [coeff_add,coeff_C_zero,coeff_mul_X_zero,add_zero,coeff_zero] using ha
  have b₀ : b=0 := by
    simpa only [coeff_add,coeff_C,coeff_C_mul_X,one_ne_zero,ite_false,ite_true,zero_add,coeff_zero] using hb
  exact nonzero.elim (fun ha => ha a₀) (fun hb => hb b₀)

/-- Two polynomial representatives of the original branch in the generic
chart of a coordinate vertex blowup. The cofactor block restricts to a
nonconstant projective map on the exceptional line. -/
structure CubicExceptionalArc (D : Branch K) (p : Fin 5) where
  fieldEquiv : K ≃ₐ[ℂ] F
  left : Fin 5 → E[X]
  right : Fin 5 → E[X]
  leftScale : F
  rightScale : F
  leftScale_ne : leftScale≠0
  rightScale_ne : rightScale≠0
  leftImage : ∀ i,fieldEquiv (D.a i)=leftScale*algebraMap E[X] F (left i)
  rightImage : ∀ i,fieldEquiv (D.b i)=rightScale*algebraMap E[X] F (right i)
  leftConstant : ∀ i,(left i).coeff 0=algebraMap ℂ E ((Pi.single p 1 : Fin 5 → ℂ) i)
  leftLinear_ne : ∀ i≠p,(left i).coeff 1≠0
  leftLinearForm : ∃ a b : Fin 5 → ℂ,
    (∀ i≠p,(left i).coeff 1=algebraMap ℂ E (a i)+algebraMap ℂ E (b i)*RatFunc.X) ∧
    (∀ i j k : Fin 5,i≠p → j≠p → k≠p → i≠j → i≠k → j≠k →
      a i*b j-b i*a j≠0 ∨ a i*b k-b i*a k≠0 ∨ a j*b k-b j*a k≠0)
  rightAtVertex : (right p).coeff 0=0
  initialPencil : ∃ N L : E,∀ i≠p,
    (right i).coeff 0*((left i).coeff 1)^2=N-algebraMap ℂ E (D.θ i)*L
  rightNonconstant : ∃ i j : Fin 5,i≠p ∧ j≠p ∧ (right j).coeff 0≠0 ∧
    Transcendental ℂ ((right i).coeff 0/(right j).coeff 0)

/-- The actual cubic window has nonconstant cofactor direction on every
vertex exceptional line. Four linear tangent forms and the original
incidence identities give the assertion, including at poles of the input. -/
theorem cubicSpanWindowExceptionalArc (D : Branch K) (full : fullProjections D 2) {d : ℕ → ℕ}
    (mixed : MixedDegrees D 2 d) (three : d 0=3)
    (unit : ∀ I : Fin 3 ↪ Fin 5,∃ (l s : ℕ) (P : BiPoly 3),
      sectionEquation D I P l s ∧ Module.finrank (pairedField D I) K*s=1) (p : Fin 5) :
    Nonempty (CubicExceptionalArc D p) := by
  obtain ⟨gen,deg,ind⟩ := cubicSpanWindowImage D full mixed three unit
  have model := minimalCubicSurface D.a D.normalized.1 ind deg
  obtain ⟨frame⟩ := minimalCubicModelFrame D.a D.normalized.1 gen full.1 model
  have vertices := cubicSpanWindowCoordinateVertices D full mixed three unit
  have noLine := minimalCubicBranchNoCoordinateLine D D.a (Or.inl rfl) ind deg
  have injective := (cubicVertexTangentOfModel frame vertices noLine p).2
  have live (i : Fin 5) (ip : i≠p) : ∃ v : cubicVertexTangent D.a p,v.val.val i≠0 := by
    cases c : frame.cone
    · exact cubicScrollTangentCoordinateNonzero frame c vertices noLine p i ip
    · exact cubicConeTangentCoordinateNonzero D frame c p i ip (vertices p)
  obtain ⟨f,a,s,sn,left,atP,U,first⟩ :=
    cubicVertexLeftArc frame vertices noLine D.normalized.1 gen full.1 p
  have tangentLive (i : Fin 5) (ip : i≠p) : (a i).coeff 1≠0 := by
    rw [first i ip]
    exact linearResidueNonzero (coefficientsNonzero U live i ip)
  obtain ⟨b,t,tn,right,zero,N,L,input,relation⟩ := cubicCofactorArc D p f a s sn left atP tangentLive
  have nonconstant := cubicExceptionalDirection (RatFunc.X:E) RatFunc.transcendental_X p D.θ
    (fun i => (U 0).val.val i) (fun i => (U 1).val.val i) D.distinct
    (fun i => (b i).coeff 0) N L input (threeMinors U injective live)
    (fun i ip => (first i ip) ▸ relation i ip)
  refine ⟨⟨f,a,b,s,t,sn,tn,left,right,atP,tangentLive,?_,zero,?_,nonconstant⟩⟩
  · exact ⟨_,_,first,threeMinors U injective live⟩
  · exact ⟨N,L,relation⟩

end
end SquareFreeQuintic
