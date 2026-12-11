/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Pencils.QuadricProjectedPencilOrder
public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Transverse.QuadricTransverseTimeDegree
public import SquareFreeQuintic.Geometry.Surfaces.Plane.Pencils.PlaneBranchPencilModel
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Transverse.QuadricTransverseDerivatives
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Projections.QuadricProjectedConic
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Transverse.QuadricTransverseTimeDegree
import SquareFreeQuintic.Geometry.Surfaces.Quadric.Projections.QuadricCentreProjection
import Mathlib.Tactic

/-! The right intersection bound in the transverse case. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset Module MvPolynomial
noncomputable section

local notation "A" => MvPolynomial (Fin 2) ℂ
local notation "B" => MvPolynomial (Fin 4) ℂ
local notation "W" => Fin 4 → ℂ
local notation "V" => Fin 5 → ℂ
local notation "P" => Fin 2 → ℂ
local notation "Points" => Fin 5 ⊕ Fin 5

/-- The three retained coordinates at the centre supported at positions zero and one. -/
def quadricTransverseCentreTriple : Fin 3 ↪ Fin 5 :=
  (Fin.castLEEmb (by decide : (3:ℕ)≤5)).trans ((Equiv.addLeft (2:Fin 5)).toEmbedding)

local notation "centreTriple" => quadricTransverseCentreTriple

private theorem liveConicAxis {h : Fin 2} (u : Fin 3 → P)
    (det : ∀ i j, i≠j → u i 0*u j 1-u i 1*u j 0≠0)
    (cone : h=0 → ∀ i, u i 1≠0) :
    ∃ i, u i 1≠0 ∧ (h=1 → u i 0≠0) := by
  fin_cases h
  · exact ⟨0,cone rfl 0,fun eq => ((show (0:Fin 2)≠1 by decide) eq).elim⟩
  · by_contra dead
    have vanishes (i : Fin 3) : u i 1=0 ∨ u i 0=0 := by
      by_cases e : u i 1=0
      · exact Or.inl e
      · exact Or.inr (not_not.mp fun live => dead ⟨i,e,fun _ => live⟩)
    have separate (i j : Fin 3) (ne : i≠j) :
        ¬(u i 1=0 ∧ u j 1=0) ∧ ¬(u i 0=0 ∧ u j 0=0) := by
      exact ⟨fun ⟨hi,hj⟩ => det i j ne (by simp [hi,hj]),
        fun ⟨hi,hj⟩ => det i j ne (by simp [hi,hj])⟩
    have h01 := separate 0 1 (by decide)
    have h02 := separate 0 2 (by decide)
    have h12 := separate 1 2 (by decide)
    rcases vanishes 0 with h₀ | h₀
    · rcases vanishes 1 with h₁ | h₁
      · exact h01.1 ⟨h₀,h₁⟩
      · exact (vanishes 2).elim (fun h₂ => h02.1 ⟨h₀,h₂⟩) (fun h₂ => h12.2 ⟨h₁,h₂⟩)
    · rcases vanishes 1 with h₁ | h₁
      · exact (vanishes 2).elim (fun h₂ => h12.1 ⟨h₁,h₂⟩) (fun h₂ => h02.2 ⟨h₀,h₂⟩)
      · exact h01.2 ⟨h₀,h₁⟩

private theorem centredConicDerivative (h : Fin 2) (b : ℂ) (u x : P) :
    eval x (pderiv 1 (quadricCentredForm h b u)) = (conicLead h b u).eval (x 0) := by
  fin_cases h <;> simp [quadricCentredForm,conicLead,Derivation.leibniz]; ring

private theorem tripleAfterCentre (j : Fin 3) :
    quadricTransverseCoordinateZero (.inl 0) (centreTriple j) := by
  have all : ∀ j, quadricTransverseCoordinateZero (.inl 0) (centreTriple j) := by decide
  exact all j

private def otherConicPoints (j : Fin 3) :=
  {t : Points // t ≠ .inl 0 ∧ quadricTransverseCoordinateZero t (centreTriple j)}

private instance (j : Fin 3) : Fintype (otherConicPoints j) :=
  inferInstanceAs (Fintype {t : Points // t ≠ .inl 0 ∧ quadricTransverseCoordinateZero t (centreTriple j)})

private theorem otherConicOrders (i : Fin 3) :
    ∑ t : otherConicPoints i, sectionPointOrder t.val = 10 := by
  fin_cases i <;> decide

set_option maxHeartbeats 2300000 in
/-- The projected time pencil from an occupied transverse centre has degree
at least ten. Two other centres contribute three each and two residual
points contribute two each on a coordinate conic with a live axis. -/
theorem quadricTransverseProjectedTimeDegree {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (h : Fin 2) (e ρ : Equiv.Perm (Fin 5)) (c : V) (E : W ≃ₗ[ℂ] W)
    (p : Fin 2 → K) (ind : AlgebraicIndependent ℂ p) (s : K) (N L : A)
    (prim : IsRelPrime N L) (ratio : aeval p N=D.n*aeval p L)
    (x : Points → P) (inj : Function.Injective x) :
    let a := quadricChartCoordinate h e c E
    (∀ j, aeval p (a j)=s*D.a j) →
    (∀ j, (a j)^2 ∣ N-C (D.θ j)*L) →
    (∀ i j, i≠j → IsRelPrime (a i) (a j)) →
    (∀ t j, eval (x t) (a (ρ j))=0 ↔ quadricTransverseCoordinateZero t j) →
    (h=0 → ∀ t j, eval (x t) (pderiv 1 (a j))≠0) →
    ∀ {l : ℕ} {Q : BiPoly 3}, fullProjections D 2 →
      sectionEquation D (quadricTransverseCentreTriple.trans ρ.toEmbedding) Q l 1 → 6 ≤ l := by
  classical
  intro a actual root cop zero cone l Q full row
  let I := quadricTransverseCentreTriple.trans ρ.toEmbedding
  let f := a ∘ I
  let o := x (.inl 0)
  let tr := taylor o
  let back := taylor (-o)
  let u (j : Fin 3) (k : Fin 2) := eval o (pderiv k (f j))
  have base (j : Fin 3) : eval o (f j)=0 := (zero _ _).mpr (tripleAfterCentre j)
  choose b shape using fun j => centredChartExpansion h e c E (I j) o (base j)
  let F (j : Fin 3) := quadricCentredForm h (b j) (u j)
  have trans (j : Fin 3) : tr (f j)=F j := shape j
  have det (i j : Fin 3) (ne : i≠j) : u i 0*u j 1-u i 1*u j 0≠0 :=
    quadricTransverseChartPairDet x inj cop zero (.inl 0) (centreTriple i) (centreTriple j)
      (quadricTransverseCentreTriple.injective.ne ne) (tripleAfterCentre i) (tripleAfterCentre j)
  obtain ⟨i,first,both⟩ := liveConicAxis u det (fun eq j => cone eq (.inl 0) (I j))
  let w (t : Points) := x t-o
  have apart (t : Points) (ne : t≠.inl 0) : w t≠0 := fun eq => ne (inj (sub_eq_zero.mp eq))
  have value (t : Points) (j : Fin 3) :
      eval (w t) (F j)=0 ↔ quadricTransverseCoordinateZero t (centreTriple j) := by
    rw [← trans,eval_taylor,sub_add_cancel]
    exact zero t (centreTriple j)
  have pairs : ∀ i : Fin 3, ∃ j k : Fin 3, i≠j ∧ i≠k ∧ j≠k ∧
      ∃ r t : Points, r ≠ .inl 0 ∧ t ≠ .inl 0 ∧
        quadricTransverseCoordinateZero r (centreTriple i) ∧
        quadricTransverseCoordinateZero r (centreTriple j) ∧
        ¬quadricTransverseCoordinateZero r (centreTriple k) ∧
        quadricTransverseCoordinateZero t (centreTriple i) ∧
        ¬quadricTransverseCoordinateZero t (centreTriple j) ∧
        quadricTransverseCoordinateZero t (centreTriple k) := by decide
  obtain ⟨j,k,ij,ik,jk,r,t,hr,ht,ri,rj,rk,ti,tj,tk⟩ := pairs i
  obtain ⟨m,G,H,_,upper,homG,homH,relPrime,_,nTime⟩ := rightLinearPrimitiveTimePencil D full I row
  have scale {J : MvPolynomial (Fin 3) ℂ} (hom : J.IsHomogeneous m) :
      aeval p (aeval f J) = s^m * aeval (D.a ∘ I) J := by
    have coords : (fun j => aeval p (f j)) = s • (D.a ∘ I) := funext fun j => actual (I j)
    rw [comp_aeval_apply,coords]
    exact hom.aeval_smul_of_algebra (D.a ∘ I) s
  have timeEq : L*aeval f G=N*aeval f H := by
    apply ind
    rw [map_mul,map_mul,scale homG,scale homH,nTime,ratio]
    ring
  have divL : L ∣ aeval f H := prim.symm.dvd_of_dvd_mul_left
    (timeEq ▸ dvd_mul_right L (aeval f G))
  have noFactor : ¬ f i ∣ L := by
    intro div
    have member : f i ∣ N-C (D.θ (I i))*L :=
      (dvd_pow_self _ two_ne_zero).trans (root (I i))
    have divN : f i ∣ N := by
      simpa using dvd_add member (dvd_mul_of_dvd_right div (C (D.θ (I i))))
    exact notUnitOfEvalZero o (base i) (prim divN div)
  have mapLeft (J : MvPolynomial (Fin 3) ℂ) : tr (aeval f J)=aeval F J := by
    rw [comp_aeval_apply]
    simp only [trans]
  have timeEq' : tr L*aeval F G=tr N*aeval F H := by
    simpa only [map_mul,mapLeft] using congrArg tr timeEq
  have divL' : tr L ∣ aeval F H := by
    simpa only [mapLeft] using map_dvd tr divL
  have noFactor' : ¬ F i ∣ tr L := by
    intro dv
    rw [← trans] at dv
    exact noFactor (by simpa only [tr,back,MvPolynomial.taylor_neg_taylor] using map_dvd back dv)
  let Y := otherConicPoints i
  obtain ⟨centres,residual⟩ := quadricTransversePencilOrders D.θ D.distinct x inj N L root cop zero
  have localOrder (t : Points) : (sectionPointOrder t:ℕ∞) ≤ L.orderAt (x t) := by
    cases t with
    | inl k => exact (centres k).2
    | inr k => exact (residual k).2
  have jets (q : Y) : ∃ ψ : A →ₐ[ℂ] quadricJetRing (sectionPointOrder q.val), ψ (F i)=0 ∧ ψ (tr L)=0 ∧
      ψ (X 0)=quadricJetQuotient (sectionPointOrder q.val) (Polynomial.X+Polynomial.C (w q.val 0)) := by
    let t := q.val
    have zl := (zero t _).mpr q.property.2
    have dy : eval (x t) (pderiv 1 (f i)) ≠ 0 := by
      have equal : eval (x t) (pderiv 1 (f i)) = (conicLead h (b i) (u i)).eval (w t 0) := by
        rw [← show w t+o=x t from sub_add_cancel ..,← eval_taylor,← pderiv_taylor,show taylor o (f i)=F i from trans i]
        exact centredConicDerivative h (b i) (u i) (w t)
      rw [equal]
      exact (conicPointNonzero h _ _ _ first both ((value t i).mpr q.property.2)).1
    obtain ⟨ψ,killF,killOrd,axis⟩ :=
      quadricChartFirstAxisJets h e c E (I i) (x t) (sectionPointOrder t) zl dy
    refine ⟨ψ.comp back,?_,?_,?_⟩
    · rw [AlgHom.comp_apply,← trans,show back (tr (f i))=f i from taylor_neg_taylor ..]
      exact killF
    · rw [AlgHom.comp_apply,show back (tr L)=L from taylor_neg_taylor ..]
      exact killOrd L (localOrder t)
    · change ψ (taylor (-o) (X 0)) = _
      rw [taylor_X,map_add,axis]
      have const : ψ (C ((-o) 0)) = quadricJetQuotient (sectionPointOrder t) (Polynomial.C ((-o) 0)) :=
        ψ.commutes ((-o) 0)
      rw [const,← map_add,add_assoc,← Polynomial.C_add]
      rfl
  have lower := quadricProjectedPencilDegree h b u i j k ij ik jk first both (w r) (w t)
    (apart r hr) (apart t ht) (fun q : Y => w q.val)
    (fun a b eq => Subtype.ext (inj (by simpa [w] using congrArg (· + o) eq)))
    (fun q => apart _ q.property.1)
    (fun q => sectionPointOrder q.val) (tr N) (tr L) G H homG homH relPrime
    ((value r i).mpr ri) ((value r j).mpr rj) (mt (value r k).mp rk)
    ((value t i).mpr ti) (mt (value t j).mp tj) ((value t k).mpr tk)
    (fun q => (value _ i).mpr q.property.2) noFactor' divL' timeEq' jets
  have ten : 10 ≤ m := (otherConicOrders i).symm.le.trans lower
  omega

set_option maxHeartbeats 2000000 in
/-- The actual transverse branch gives
the second coordinatewise model. -/
theorem quadricZeroFixedTransverseModel {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) (degree : projectedDegree D.a 2 2) (bir : blockField D.a=⊤)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (endpoint : d 0=2)
    (z : ℂ) (zero : ∀ j, branchTimeCoordinateLeft D z j=0)
    (e ρ : Equiv.Perm (Fin 5)) (c : V) (live : ∀ i, c i≠0) (relation : ∑ i,c i • D.a i=0)
    (F : B) (hom : F.IsHomogeneous 2) (irr : Irreducible F)
    (kernel : ∀ G, fibreCentreRayMap (D.a ∘ cubicCommonPlaneCoordinates e) G=0 ↔ F∣G)
    (Q : QuadraticForm ℂ W) (form : ∀ w, Q w=aeval w F)
    (adjacent : ∀ i j, i≠j →
      (fibreCentreOnProjectedSurface D.a (quadricLeftCentre c (ρ i) (ρ j)) ↔ j=i+1 ∨ i=j+1))
    (cross : ∀ i : Fin 5, Q.polarBilin
      (quadricLeftCentre c (ρ i) (ρ (i+1)) ∘ cubicCommonPlaneCoordinates e)
      (quadricLeftCentre c (ρ (i+1)) (ρ (i+3)) ∘ cubicCommonPlaneCoordinates e)≠0) :
    9 ≤ d 1 ∧ 12 ≤ d 2 := by
  obtain ⟨h,E,x,p,s,N,L,inj,ind,_,prim,ratio,value,root,cop,incidence,cone⟩ :=
    quadricZeroFixedTransverseChart D full degree bir mixed z zero
      e ρ c live relation F hom irr kernel Q form adjacent cross
  have left := (quadricAffineTransverseTimeDegree D full mixed h e ρ c E p ind s N L prim ratio x inj
    value root cop incidence cone).1
  rw [endpoint] at left
  refine ⟨by omega,?_⟩
  let I := quadricTransverseCentreTriple.trans ρ.toEmbedding
  obtain ⟨finite,l,r,eqn,_,rightPositive,row⟩ := pairedSectionExists D (Or.inl rfl) full I
  let _ := finite
  let w := quadricLeftCentre c (ρ 0) (ρ 1)
  have supp := quadricLeftCentreSupport c live _ _ (ρ.injective.ne (by decide : (0:Fin 5)≠1))
  have wLive : w≠0 := by
    intro zero
    change Function.support w = _ at supp
    rw [zero,Function.support_zero] at supp
    exact (Set.notMem_empty (ρ 0)) (supp.symm ▸ Set.mem_insert _ _)
  have onW : fibreCentreOnProjectedSurface D.a w :=
    (adjacent 0 1 (by decide)).mpr (Or.inl rfl)
  have vanish (i : Fin 3) : w (I i)=0 := by
    rw [←Function.notMem_support]
    rw [supp]
    change ρ (centreTriple i) ∉ {ρ 0,ρ 1}
    have miss := tripleAfterCentre i
    change centreTriple i ≠ 0 ∧ centreTriple i ≠ 1 at miss
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff,ρ.injective.eq_iff,not_or] using miss
  have one := (quadricLeftProjectionDegreeOneIff D full degree bir I row).mpr ⟨w,wLive,onW,vanish⟩
  have positive : 0 < finrank (pairedField D I) K := Module.finrank_pos
  obtain ⟨k,rr⟩ := (mul_eq_one_iff_of_one_le positive rightPositive).mp one
  subst r
  have lLarge := quadricTransverseProjectedTimeDegree D h e ρ c E p ind s N L prim ratio x inj
    value root cop incidence cone full row
  have right := (surfaceProjectionIntersectionBounds D I full mixed row).2.1
  rw [k,one_mul] at right
  omega

end
end SquareFreeQuintic
