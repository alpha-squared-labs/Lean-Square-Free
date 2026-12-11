/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreRegularSection
public import SquareFreeQuintic.Geometry.Cones.Sections.ConePairEuler
import Mathlib.Tactic

/-! Parallel lines inside the actual common section. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset
noncomputable section

local notation "A₂" => MvPolynomial (Fin 2) ℂ
local notation "A₅" => MvPolynomial (Fin 5) ℂ
local notation "Pl" => MvPolynomial FibreCentrePluckerIndex ℂ

/-- Incidence property defining the support of a projective surface Chow
hypersurface on the Grassmannian. A line is represented by its actual
two-by-two minors, and intersection requires a nonzero homogeneous point. -/
def fibreCentreLineIncidence (I : Ideal A₅) (P : Pl) : Prop :=
  ∀ (v w : Fin 5 → ℂ), (∀ a b : ℂ,a • v + b • w=0 → a=0 ∧ b=0) →
    (eval (fun s : FibreCentrePluckerIndex => v s.val.1*w s.val.2-w s.val.1*v s.val.2) P=0 ↔
      ∃ a b : ℂ,(a ≠ 0 ∨ b ≠ 0) ∧ ∀ F∈I,aeval (a • v + b • w) F=0)

/-- Restriction to the pencil whose affine lines are z₀+λz₁=t. -/
def fibreCentrePencilRestriction (basis : Fin 3 → Fin 5 → ℂ) (l : ℂ) : Pl →ₐ[ℂ] Polynomial ℂ :=
  (aeval ![Polynomial.X,1,Polynomial.C l]).comp (aeval (fibreCentreLineRestriction basis))

private theorem evaluation (basis : Fin 3 → Fin 5 → ℂ) (l t : ℂ) (P : Pl) :
    (fibreCentrePencilRestriction basis l P).eval t =
      eval (fun j => eval ![t,1,l] (fibreCentreLineRestriction basis j)) P := by
  have comp : (Polynomial.aeval t).comp (aeval (R := ℂ) ![Polynomial.X,1,Polynomial.C l]) =
      aeval (R := ℂ) ![t,1,l] := by
    apply algHom_ext
    intro j
    fin_cases j <;> simp
  change Polynomial.aeval t (aeval ![Polynomial.X,1,Polynomial.C l] _) = _
  rw [←AlgHom.comp_apply,comp]
  exact comp_aeval_apply _ (aeval (R := ℂ) ![t,1,l]) P

private theorem basisExpansion (E : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 5 → ℂ)) (u : Fin 3 → ℂ) (s : Fin 5) :
    ∑ j,u j*E (Pi.single j 1) s = E u s := by
  have eqn : ∑ j,u j • (Pi.single j 1 : Fin 3 → ℂ) = u := by
    funext a
    simp [Pi.single_apply,Finset.sum_apply]
  conv_rhs => rw [←eqn,map_sum]
  simp [Finset.sum_apply]

/-- Evaluation of the restricted polynomial is evaluation at the actual
ambient minors of two generators of the pencil line. This also makes
restriction independent of a representative modulo Plücker relations. -/
theorem fibreCentrePencilValue (E : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 5 → ℂ)) (l t : ℂ) (P : Pl) :
    let v : Fin 3 → ℂ := ![1,-t,0]
    let w : Fin 3 → ℂ := ![0,l,-1]
    (fibreCentrePencilRestriction (fun j => E (Pi.single j 1)) l P).eval t =
      eval (fun s : FibreCentrePluckerIndex => E v s.val.1 * E w s.val.2 - E w s.val.1 * E v s.val.2) P := by
  intro v w
  rw [evaluation]
  apply congrArg (fun y : FibreCentrePluckerIndex → ℂ => eval y P)
  funext s
  have cross : ![v 1*w 2-v 2*w 1,v 2*w 0-v 0*w 2,v 0*w 1-v 1*w 0] = ![t,1,l] := by simp [v,w]
  have rel := fibreCentreLineMinor (fun j => E (Pi.single j 1)) v w s
  simpa only [cross,basisExpansion,aeval_eq_eval] using rel

private theorem affineEmbedding (i : Fin 5) (k : Fin 4) (h : Fin 3) (c : ℂ) (b : Fin 3 → ℂ) (d : Fin 2 → ℂ)
    (z : Fin 2 → ℂ) (F : A₅) :
    aeval (fibreCentrePlaneEmbedding i k h c b d (Fin.cons 1 (-z))) F =
      eval z (fibreCentreProjectiveSection i k h (fibreCentreAffineCut c b) d F) := by
  let E := fibreCentrePlaneEmbedding i k h c b d
  let G := fibreCentreProjectiveSection i k h (fibreCentreAffineCut c b) d
  have eqn : aeval (R := ℂ) (E (Fin.cons 1 (-z))) = (aeval z).comp G := by
    apply algHom_ext
    intro j
    rw [aeval_X,AlgHom.comp_apply]
    exact (basisExpansion E _ _).symm.trans (fibreCentreSliceBasisCoordinates i k h c b d z j).symm
  exact DFunLike.congr_fun eqn F

private theorem coneScale (I : Ideal A₅) (hom : ∀ F∈I, ∀ n,homogeneousComponent n F∈I)
    (p : Fin 5 → ℂ) (onCone : ∀ F∈I,aeval p F=0) (a : ℂ) (F : A₅) (mem : F∈I) : aeval (a • p) F=0 := by
  conv_lhs => rw [←sum_homogeneousComponent F,map_sum]
  exact sum_eq_zero fun n _ => by rw [(homogeneousComponent_isHomogeneous n F).aeval_smul,onCone _ (hom F mem n),smul_zero]

private theorem noInfinitePoint (I : Ideal A₅) [I.IsPrime] (i : Fin 5) (k : Fin 4) (h : Fin 3) (c : ℂ)
    (b : Fin 3 → ℂ) (d : Fin 2 → ℂ) (away : fibreCentreNoInfinity (OAI.QuarticPowerFree.genericPoint I) i k h d b)
    (v : Fin 3 → ℂ) (zero : v 0=0) (onCone : ∀ F∈I,aeval (fibreCentrePlaneEmbedding i k h c b d v) F=0) : v=0 := by
  let E := fibreCentrePlaneEmbedding i k h c b d
  let z := E v
  have lies : fibreCentreOnProjectedSurface (OAI.QuarticPowerFree.genericPoint I) z :=
    fun F _ _ van => onCone F ((OAI.QuarticPowerFree.aeval_genericPoint_eq_zero_iff I F).mp van)
  have hit : z=0 := by
    apply away z lies
    · simpa [z,E,fibreCentrePlaneEmbedding] using zero
    · simp only [z,E,fibreCentrePlaneEmbedding,LinearMap.pi_apply,Fin.insertNth_apply_succAbove,
        Fin.insertNth_apply_same,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
    · simp only [z,E,fibreCentrePlaneEmbedding,LinearMap.pi_apply,Fin.insertNth_apply_succAbove,
        Fin.insertNth_apply_same,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,
        LinearMap.proj_apply,smul_eq_mul,zero,mul_zero,zero_add]
  exact fibreCentrePlaneEmbeddingInjective i k h c b d (hit.trans (map_zero E).symm)

/-- The specialized Chow equation vanishes precisely at the parallel-line
parameters arising from the actual finite affine support. This uses only
Grassmannian incidence and exclusion of points at infinity. -/
theorem fibreCentrePencilIncidence (I : Ideal A₅) [I.IsPrime]
    (hom : ∀ F∈I, ∀ n,homogeneousComponent n F∈I) (P : Pl) (inc : fibreCentreLineIncidence I P)
    (i : Fin 5) (k : Fin 4) (h : Fin 3) (c : ℂ) (b : Fin 3 → ℂ) (d : Fin 2 → ℂ)
    (infty : fibreCentreNoInfinity (OAI.QuarticPowerFree.genericPoint I) i k h d b) (l t : ℂ) :
    let J := I.map (fibreCentreProjectiveSection i k h (fibreCentreAffineCut c b) d).toRingHom
    (fibreCentrePencilRestriction (fibreCentreSliceBasis i k h c b d) l P).eval t=0 ↔
      ∃ z : Fin 2 → ℂ,J ≤ vanishingIdeal ℂ {z} ∧ z 0 + l*z 1 = t := by
  intro J
  let E := fibreCentrePlaneEmbedding i k h c b d
  let G := fibreCentreProjectiveSection i k h (fibreCentreAffineCut c b) d
  let v : Fin 3 → ℂ := ![1,-t,0]
  let w : Fin 3 → ℂ := ![0,l,-1]
  have plane (z : Fin 2 → ℂ) : J ≤ vanishingIdeal ℂ {z} ↔ ∀ F∈I,aeval (E (Fin.cons 1 (-z))) F=0 := by
    rw [show J=I.map G.toRingHom from rfl,Ideal.map_le_iff_le_comap]
    exact forall_congr' fun F => forall_congr' fun _ => (mem_vanishingIdeal_singleton_iff z (G F)).trans
      (by rw [affineEmbedding]; rfl)
  have basis (a b : ℂ) : E (a • v + b • w) = a • E v + b • E w := by simp
  have ind (a b : ℂ) (rel : a • E v + b • E w=0) : a=0 ∧ b=0 := by
    have eqn := fibreCentrePlaneEmbeddingInjective i k h c _ d ((basis a b).trans (rel.trans (map_zero E).symm))
    exact ⟨by simpa [v,w] using congrFun eqn 0,by simpa [v,w] using congrFun eqn 2⟩
  rw [show fibreCentreSliceBasis i k h c b d = (fun j => E (Pi.single j 1)) from rfl,
    fibreCentrePencilValue,inc _ _ ind]
  constructor
  · rintro ⟨a,β,nz,hit⟩
    have hit' : ∀ F∈I,aeval (E (a • v + β • w)) F=0 := by rwa [basis]
    have na : a≠0 := by
      rintro rfl
      have eqn := noInfinitePoint I i k h c b d infty _ (by simp [v,w]) hit'
      exact (nz.resolve_left (not_ne_iff.mpr rfl)) (by simpa [v,w] using congrFun eqn 2)
    let z : Fin 2 → ℂ := ![t-l*(β/a),β/a]
    have norm : Fin.cons 1 (-z) = a⁻¹ • (a • v + β • w) := by
      funext j
      fin_cases j <;> simp [z,v,w,Pi.smul_apply,smul_eq_mul,na] <;> field_simp
      ring
    refine ⟨z,(plane z).mpr ?_,by simp [z]⟩
    rw [norm,map_smul]
    exact coneScale I hom _ hit' _
  · rintro ⟨z,mem,eqn⟩
    refine ⟨1,z 1,Or.inl one_ne_zero,?_⟩
    have coords : (1:ℂ) • v + z 1 • w = Fin.cons 1 (-z) := by
      funext j
      fin_cases j
      · simp [v,w]
      · simp [v,w,←eqn]; ring
      · change (1:ℂ)*0 + z 1*(-1) = -z 1
        ring
    rw [←basis,coords]
    exact (plane z).mp mem

end
end SquareFreeQuintic
