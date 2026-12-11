/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Cones.Charts.ConeAffinePrimes
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundaryConeCycle
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Charts.FibreBoundaryChartBaseChange
import all SquareFreeQuintic.Geometry.Cones.Charts.ConeAffineChart
import all SquareFreeQuintic.Geometry.Cones.Charts.ConeAffinePrimes
import all SquareFreeQuintic.Geometry.Fibres.Boundary.Charts.FibreBoundaryChartBaseChange
import Mathlib.Tactic

/-! The actual base-product cone and its incidence equations on a double affine chart. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra
local notation "A₈" => MvPolynomial (Fin 8) ℂ

private theorem transportedEval {T E : Type*} [CommRing T] [Algebra ℂ T] [Field E] [Algebra ℂ E]
    (t : T →ₐ[ℂ] E) (x z : Fin 5 → T) (e : A₈ →ₐ[ℂ] E) (p q : Fin 5) (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8)
    (u v : E) (nu : u≠0) (nv : v≠0)
    (left : ∀ i,t (x i)=u*e (fibreBoundaryAffineBlock p (idx ∘ Sum.inl) i))
    (right : ∀ i,t (z i)=v*e (fibreBoundaryAffineBlock q (idx ∘ Sum.inr) i))
    {F : BiPoly 5} {a b : ℕ} (deg : bidegree F a b) :
    t (aeval (Sum.elim x z) F)=0 ↔ e (coneAffineDehom p q idx F)=0 := by
  rw [comp_aeval_apply,dehomEval]
  have eqn : t ∘ Sum.elim x z=Sum.elim (fun i => u*e (fibreBoundaryAffineBlock p (idx ∘ Sum.inl) i))
      (fun i => v*e (fibreBoundaryAffineBlock q (idx ∘ Sum.inr) i)) := by
    funext i; cases i with | inl i => exact left i | inr i => exact right i
  change aeval (t ∘ Sum.elim x z) F=0 ↔ _
  rw [eqn,bidegreeEvalScale F deg]
  simp [nu,nv,Function.comp_def]

/-- On every chart whose base pivot survives, the scheme-theoretic image
of the base-product ideal is exactly the extension of the normalized base kernel. -/
theorem fibreBoundaryProductConeChart {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K)
    (p q : Fin 5) (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8) (xp : x p≠0) :
    (fibreBoundaryProductCone x).map (coneAffineDehom p q idx).toRingHom =
      (RingHom.ker (fibreBoundaryBaseEvaluation x p).toRingHom).map (rename (idx ∘ Sum.inl)).toRingHom := by
  let I := fibreBoundaryProductCone x
  let δ := coneAffineDehom p q idx
  let b := (blockField x).val.comp (fibreBoundaryBaseEvaluation x p)
  let j := rename (R := ℂ) (idx ∘ Sum.inl)
  let Q := (RingHom.ker (fibreBoundaryBaseEvaluation x p).toRingHom).map j.toRingHom
  let sep := fibreBoundarySeparateChart idx
  let g := (MvPolynomial.mapAlgHom (σ := Fin 4) b).comp sep.toAlgHom
  let Y := fibreBoundaryAffineBlock p (idx ∘ Sum.inl)
  let Z := fibreBoundaryAffineBlock q (idx ∘ Sum.inr)
  have basKer : RingHom.ker b.toRingHom=RingHom.ker (fibreBoundaryBaseEvaluation x p).toRingHom := by
    ext H
    change (blockField x).val _=0 ↔ _
    exact (map_eq_zero_iff (blockField x).val (blockField x).val.injective)
  have gker : RingHom.ker g.toRingHom=Q := by
    apply sep.toRingEquiv.idealComapOrderIso.symm.injective
    change (Ideal.comap sep.toRingHom (RingHom.ker (MvPolynomial.map b.toRingHom))).map sep.toRingHom=_
    rw [Ideal.map_comap_of_surjective sep.toRingEquiv.toRingHom sep.surjective,MvPolynomial.ker_map,basKer]
    change _ = ((RingHom.ker (fibreBoundaryBaseEvaluation x p).toRingHom).map j.toRingHom).map sep.toRingHom
    rw [Ideal.map_map,separateBase]
  let z : Fin 5 → MvPolynomial (Fin 4) K := q.insertNth (1 : MvPolynomial (Fin 4) K) X
  have bx (i : Fin 4) : b (X i)=x (p.succAbove i)/x p := by simp [b,fibreBoundaryBaseEvaluation]
  have gy (i) : g (Y i)=C (x i/x p) := by
    rcases p.eq_self_or_eq_succAbove i with rfl|⟨k,rfl⟩ <;>
      simp [g,Y,sep,fibreBoundaryAffineBlock,fibreBoundarySeparateChart,bx,xp]
  have gz (i) : g (Z i)=z i := by
    rcases q.eq_self_or_eq_succAbove i with rfl|⟨k,rfl⟩ <;>
      simp [g,Z,z,sep,fibreBoundaryAffineBlock,fibreBoundarySeparateChart]
  have free (i : Fin 5) : fibreBoundaryCoordinateBlock K (Function.Embedding.refl _) i=X i :=
    (Function.Embedding.refl (Fin 5)).injective.extend_apply ..
  let T := MvPolynomial (Fin 5) K
  let U := MvPolynomial (Fin 4) K
  let τ := (aeval (R := K) z).restrictScalars ℂ
  let k := IsScalarTower.toAlgHom ℂ U (FractionRing U)
  let t := k.comp τ
  let e := k.comp g
  have un (i) : t (C (x i))=k (C (x p))*e (Y i) := by
    change k (aeval z (C (x i)))=k (C (x p))*k (g (Y i))
    rw [aeval_C,gy,←map_mul,←map_mul, mul_div_cancel₀ _ xp]; rfl
  have vn (i) : t (X i)=1*e (Z i) := by change k (aeval z (X i))=1*k (g (Z i)); rw [aeval_X,gz,one_mul]
  have kn : k (C (x p))≠0 := (map_ne_zero_iff k (IsFractionRing.injective U _)).mpr ((map_ne_zero_iff C (C_injective _ _)).mpr xp)
  change I.map δ.toRingHom=Q
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    apply homogeneousLe (fibreBoundaryProductConePieces x).2.1
    intro F a h deg mem
    have vanish := (scaleDegreeMem _ _ deg).mp mem
    simp only [funext free] at vanish
    have zero := (transportedEval t (C ∘ x) X e p q idx _ 1 kn one_ne_zero un vn deg).mp (vanish ▸ map_zero t)
    rw [←gker]
    exact (map_eq_zero_iff k (IsFractionRing.injective U _)).mp zero
  · apply Ideal.map_le_iff_le_comap.mpr
    intro H hH
    obtain ⟨n,F,deg,eqn⟩ := coneAffineHomogeneousLift p q idx (j H)
    let L := FractionRing T
    let s := IsScalarTower.toAlgHom ℂ T L
    let a (i : Fin 5) := s (C (x i))
    let w (i : Fin 5) := s (X i)
    have ns : Function.Injective s := IsFractionRing.injective T L
    have na : a p≠0 := (map_ne_zero_iff s ns).mpr ((map_ne_zero_iff C (C_injective _ _)).mpr xp)
    have nw : w q≠0 := (map_ne_zero_iff s ns).mpr (X_ne_zero q)
    let ev := aeval (R := ℂ) (Sum.elim (fun i => a (p.succAbove i)/a p) (fun i => w (q.succAbove i)/w q) ∘ idx.symm)
    have ⟨left,right⟩ := chartValues a w p q idx na nw
    let embed := (IsScalarTower.toAlgHom ℂ K L)
    have base (i : Fin 5) : embed (x i)=a i := IsScalarTower.algebraMap_apply K T L _
    have evBase : ev.comp j=embed.comp b := by
      apply algHom_ext
      intro i
      simp [ev,j,bx,base]
    have zero : ev (δ F)=0 := by
      rw [show δ F=j H from eqn]
      change (ev.comp j) H=0
      rw [evBase]; change embed (b H)=0
      exact (show b H=0 from (congrArg (blockField x).val (show fibreBoundaryBaseEvaluation x p H=0 from hH)).trans (map_zero _)) ▸ map_zero _
    have killed := (transportedEval s (C ∘ x) X ev p q idx _ _ na nw left right deg).mpr zero
    have belongs : F∈I := (scaleDegreeMem _ _ deg).mpr (by rw [funext free]; exact (map_eq_zero_iff s ns).mp killed)
    change j H∈I.map δ.toRingHom
    rw [←eqn]
    exact Ideal.mem_map_of_mem δ.toRingHom belongs

/-- Dehomogenizing the entire cone intersection yields precisely
the eight-variable incidence ideal, in the base-first order. -/
theorem fibreBoundaryIncidenceConeChart {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K)
    (p q : Fin 5) (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8) (xp : x p≠0) (θ : Fin 5 → ℂ) (d : ℕ) :
    let N := fibreBoundaryProductCone x ⊔ fibreBoundaryIncidenceAt θ (fun i => (X (.inl i) : BiPoly 5)) (fun i => X (.inr i)) d
    N.map (coneAffineDehom p q idx).toRingHom=fibreBoundaryAffineIncidenceIdeal x θ p q d idx := by
  intro N
  dsimp only [N,fibreBoundaryAffineIncidenceIdeal]
  rw [Ideal.map_sup,fibreBoundaryProductConeChart x p q idx xp,fibreBoundaryIncidenceAtMap]
  simp [Function.comp_def,coneAffineDehom]

end
end SquareFreeQuintic
