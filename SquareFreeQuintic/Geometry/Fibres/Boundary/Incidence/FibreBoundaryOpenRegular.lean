/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundaryChartEuler
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Incidence.FibreBoundaryInteriorCone
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Tactic

/-! Successive incidence rows on a chart with invertible leading base coordinates. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section
local notation "A₈" => MvPolynomial (Fin 8) ℂ

private theorem regularBinomial {R : Type*} [CommRing R] {a : R} (ha : IsUnit a) (b : R)
    {h : ℕ} (pos : 0<h) : IsRegular (Polynomial.C a*Polynomial.X^h-Polynomial.C b) := by
  obtain ⟨u,rfl⟩ := ha
  have eqn : Polynomial.C (u:R)*Polynomial.X^h-Polynomial.C b =
      Polynomial.C (u:R)*(Polynomial.X^h-Polynomial.C ((↑u⁻¹:R)*b)) := by
    rw [mul_sub,←map_mul,←mul_assoc,Units.mul_inv,one_mul]
  rw [eqn]
  exact (u.isUnit.map Polynomial.C).isRegular.mul (Polynomial.monic_X_pow_sub_C _ pos.ne').isRegular

private theorem rowTest {R : Type*} [CommRing R] (s : A₈ →+* R)
    (p : Fin 5) (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8) (θ : Fin 5 → ℂ)
    (d h : ℕ) (pos : 0<h) (B : Ideal (MvPolynomial (Fin 4) ℂ)) (k : Fin 4) (away : k.succ≠1)
    (T : Set (Fin 5)) (fresh : k.succ∉T) :
    let δ := coneAffineDehom p 0 idx
    let f (i : Fin 5) := δ (fibreBoundaryConeRelation θ d h i)
    let I := B.map (rename (idx ∘ Sum.inl)).toRingHom ⊔ Ideal.span (f '' T)
    I≤RingHom.ker s → IsUnit (s (fibreBoundaryAffineBlock p (idx ∘ Sum.inl) k.succ)^d) →
    I.colon {f k.succ}≤RingHom.ker s := by
  classical
  intro δ f I kill unit
  let j := idx (.inr k)
  let Y := fibreBoundaryAffineBlock p (idx ∘ Sum.inl)
  let Z := fibreBoundaryAffineBlock 0 (idx ∘ Sum.inr)
  let φ : A₈ →+* Polynomial R := eval₂Hom (Polynomial.C.comp (s.comp C))
    (fun i => if i=j then Polynomial.X else Polynomial.C (s (X i)))
  let c : A₈ →+* Polynomial R := Polynomial.C.comp s
  have constants (r : ℂ) : φ (C r)=c (C r) := by simp [φ,c]
  have fixed (i : Fin 8) (ne : i≠j) : φ (X i)=c (X i) := by simp [φ,c,ne]
  have special : φ (X j)=Polynomial.X := by simp [φ]
  have restore : (Polynomial.evalRingHom (s (X j))).comp φ=s := by
    apply ringHom_ext
    · intro r; simp [φ]
    · intro i; by_cases eqn : i=j <;> simp [φ,eqn]
  have base : φ.comp (rename (R := ℂ) (idx ∘ Sum.inl)).toRingHom =
      c.comp (rename (idx ∘ Sum.inl)).toRingHom := by
    apply ringHom_ext
    · intro r; simpa using constants r
    · intro i; simpa using fixed (idx (.inl i)) (by simp [j])
  have y (i : Fin 5) : φ (Y i)=c (Y i) := by
    rcases p.eq_self_or_eq_succAbove i with rfl|⟨m,rfl⟩
    · simp [Y,fibreBoundaryAffineBlock]
    · simpa [Y,fibreBoundaryAffineBlock] using fixed (idx (.inl m)) (by simp [j])
  have z (i : Fin 5) (ne : i≠k.succ) : φ (Z i)=c (Z i) := by
    cases i using Fin.cases with
    | zero => simp [Z,fibreBoundaryAffineBlock]
    | succ m =>
      simpa [Z,fibreBoundaryAffineBlock,Fin.insertNth_zero'] using fixed (idx (.inr m)) (by simpa [j] using (show m≠k from fun eqn => ne (eqn ▸ rfl)))
  have zk : φ (Z k.succ)=Polynomial.X := by simpa [Z,fibreBoundaryAffineBlock,Fin.insertNth_zero',j] using special
  let v (i : Fin 5) := Y i^d * Z i^h
  let b (i : Fin 5) := C (1-incidenceWeight θ 0 1 i)*v 0+C (incidenceWeight θ 0 1 i)*v 1
  have row (i : Fin 5) : f i=v i-b i := by simp [f,δ,fibreBoundaryConeRelation,coneAffineDehom,v,b,Y,Z,sub_sub]
  have vfix (i : Fin 5) (ne : i≠k.succ) : φ (v i)=c (v i) := by simp only [v,map_mul,map_pow,y,z i ne]
  have bfix (i : Fin 5) : φ (b i)=c (b i) := by
    simp only [b,map_add,map_mul,constants,vfix 0 (Fin.succ_ne_zero _).symm,vfix 1 away.symm]
  have inside : I≤RingHom.ker φ := by
    have vanish {F : A₈} (mem : F∈I) : c F=0 := by
      change Polynomial.C (s F)=0
      rw [show s F=0 from kill mem,map_zero]
    refine sup_le (Ideal.map_le_iff_le_comap.mpr ?_) (Ideal.span_le.mpr ?_)
    · intro a ha
      exact (DFunLike.congr_fun base a).trans (vanish (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ ha)))
    · rintro _ ⟨i,hi,rfl⟩
      change φ (f i)=0
      have eqn : φ (f i)=c (f i) := by rw [row,map_sub,map_sub,vfix i (fun eqn => fresh (eqn ▸ hi)),bfix]
      exact eqn.trans (vanish (Ideal.mem_sup_right (Ideal.subset_span ⟨i,hi,rfl⟩)))
  have reg : IsRegular (φ (f k.succ)) := by
    rw [row,map_sub,bfix]
    change IsRegular (φ (Y k.succ^d*Z k.succ^h)-Polynomial.C (s (b k.succ)))
    rw [map_mul,map_pow,map_pow,y,zk]
    simpa only [c,RingHom.comp_apply,map_pow] using regularBinomial unit (s (b k.succ)) pos
  intro F mem
  have zero : φ (F*f k.succ)=0 := inside (Submodule.mem_colon_singleton.mp mem)
  rw [map_mul] at zero
  have van := reg.right (zero.trans (zero_mul _).symm)
  have val : s F=0 := by
    rw [←restore,RingHom.comp_apply,van,map_zero]
  exact val

universe u

private theorem localColonTest {R : Type u} [CommRing R] (I : Ideal R) (f a : R) (d : ℕ) (P : PrimeSpectrum R)
    (live : a∉P.asIdeal)
    (test : ∀ {V : Type u} [CommRing V] (s : R →+* V), I≤RingHom.ker s → IsUnit (s a^d) → I.colon {f}≤RingHom.ker s) :
    let ρ := algebraMap R (Localization.AtPrime P.asIdeal)
    (I.colon {f}).map ρ=I.map ρ := by
  intro ρ
  let L := I.map ρ
  let s := (Ideal.Quotient.mk L).comp ρ
  have unit : IsUnit (s a^d) := ((IsLocalization.map_units (Localization.AtPrime P.asIdeal)
    (⟨a,live⟩ : P.asIdeal.primeCompl)).map (Ideal.Quotient.mk L)).pow _
  have kill : I≤RingHom.ker s := fun _ mem => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem ρ mem)
  have elim := test s kill unit
  apply le_antisymm _ (Ideal.map_mono Ideal.le_colon)
  apply Ideal.map_le_iff_le_comap.mpr
  intro F mem
  have eqn : Ideal.Quotient.mk L (ρ F)=0 := elim mem
  exact (Ideal.Quotient.eq_zero_iff_mem (I := L)).mp eqn

/-- On the opposite zeroth chart, any new positive-power row is regular locally
after the earlier rows, wherever its leading base coordinate is invertible.
The earlier row indices may be any set disjoint from the new index. -/
theorem fibreBoundaryOpenRowColon (p : Fin 5) (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8) (θ : Fin 5 → ℂ)
    (d h : ℕ) (pos : 0<h) (B : Ideal (MvPolynomial (Fin 4) ℂ)) (k : Fin 4) (away : k.succ≠1)
    (T : Set (Fin 5)) (fresh : k.succ∉T) (P : PrimeSpectrum A₈)
    (live : fibreBoundaryAffineBlock p (idx ∘ Sum.inl) k.succ∉P.asIdeal) :
    let δ := coneAffineDehom p 0 idx
    let f (i : Fin 5) := δ (fibreBoundaryConeRelation θ d h i)
    let I := B.map (rename (idx ∘ Sum.inl)).toRingHom ⊔ Ideal.span (f '' T)
    let ρ := algebraMap A₈ (Localization.AtPrime P.asIdeal)
    (I.colon {f k.succ}).map ρ=I.map ρ := by
  intro δ f I
  exact localColonTest I (f k.succ) _ d P live (fun s => rowTest s p idx θ d h pos B k away T fresh)

end
end SquareFreeQuintic
