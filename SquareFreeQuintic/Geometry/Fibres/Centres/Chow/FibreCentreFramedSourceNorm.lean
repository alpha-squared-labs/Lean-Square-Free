/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Projections.FibreCentreCoordinateNorm
public import SquareFreeQuintic.Geometry.Fibres.Centres.Projections.FibreCentreProjectionPair
public import SquareFreeQuintic.Geometry.Fibres.Centres.Limits.FibreCentreCommonSectionLimit
public import SquareFreeQuintic.Geometry.Fibres.Centres.Pencils.FibreCentreSourceDivisor
import all SquareFreeQuintic.Geometry.Fibres.Centres.Projections.FibreCentreFiniteProjection
import all SquareFreeQuintic.Geometry.Fibres.Centres.Pencils.FibreCentreSourceDivisor
import Mathlib.Tactic

/-! Source Chow values and norms on an arbitrary affine frame of a full-degree regular plane. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset OAI.QuarticPowerFree
noncomputable section
local notation "A₂" => MvPolynomial (Fin 2) ℂ
local notation "A₄" => MvPolynomial (Fin 4) ℂ
local notation "A₅" => MvPolynomial (Fin 5) ℂ
local notation "Pl" => MvPolynomial FibreCentrePluckerIndex ℂ

/-- The two full affine equations, as parameters of the translating family.
The fibre at parameter zero is the requested plane, including its intercepts. -/
def fibreCentreFrameIntercepts (i : Fin 5) (x y : A₅) : A₂ →ₐ[ℂ] A₄ :=
  aeval ![TauCeti.dehomogenize i y,TauCeti.dehomogenize i x]

/-- Coordinates reconstructing the five homogeneous entries of the plane
from two intercept parameters and its two free affine coordinates. -/
structure FibreCentreAffinePlaneFrame (i : Fin 5) (x y : A₅) where
  free : Fin 2 → A₄
  offset : Fin 5 → A₂
  dir : Fin 2 → Fin 5 → ℂ
  affine : ∀ j,(i.insertNth (α := fun _ => A₄) 1 X) j=
    fibreCentreFrameIntercepts i x y (offset j)+free 0*C (dir 0 j)+free 1*C (dir 1 j)
  infinity : ∀ k,dir k i=0
  independent : ∀ a b : ℂ,a • dir 0+b • dir 1=0 → a=0 ∧ b=0
  parallel : ∀ a b : ℂ,eval (a • dir 0+b • dir 1) x=0 ∧ eval (a • dir 0+b • dir 1) y=0

/-- Oriented basis with the affine point first and the two
signed directions next, matching the dual line equation. -/
def fibreCentreFrameBasis {i : Fin 5} {x y : A₅} (B : FibreCentreAffinePlaneFrame i x y) : Fin 3 → Fin 5 → ℂ :=
  ![fun j => eval (0 : Fin 2 → ℂ) (B.offset j),-B.dir 0,-B.dir 1]

private theorem frameInfinity {i : Fin 5} {x y : A₅} (B : FibreCentreAffinePlaneFrame i x y)
    (I : Ideal A₅) (P : Pl) (inc : fibreCentreLineIncidence I P)
    (off : ∀ z∈zeroLocus ℂ (fibreCentreCutIdeal I [x,y]),z i=0 → z=0) :
    eval (fibreCentreMinors (B.dir 0) (B.dir 1)) P≠0 := by
  intro zero
  obtain ⟨a,b,nz,hit⟩ := (inc _ _ B.independent).mp zero
  let z := a • B.dir 0+b • B.dir 1
  have van : fibreCentreCutIdeal I [x,y]≤RingHom.ker (aeval z).toRingHom :=
    sup_le (sup_le (fun f hf => hit f hf) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (B.parallel a b).1)))
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (B.parallel a b).2))
  have dead := off z (fun f hf => van hf) (by simp [z,B.infinity])
  obtain ⟨ha,hb⟩ := B.independent a b dead
  exact nz.elim (· ha) (· hb)

private theorem frameFibre (i : Fin 5) (x y : A₅) (I : Ideal A₅) :
    let J := I.map (TauCeti.dehomogenize i).toRingHom
    let T := fibreCentreAffineSectionIdeal I i x y
    let π := fibreCentreFrameIntercepts i x y
    J≤T ∧ ∀ f : A₂,Ideal.Quotient.mk T (π f)=algebraMap ℂ (A₄ ⧸ T) (eval (0 : Fin 2 → ℂ) f) := by
  intro J T π
  let δ := TauCeti.dehomogenize (R := ℂ) i
  have cut : T=(J⊔Ideal.span {δ x})⊔Ideal.span {δ y} := by
    change (((I⊔Ideal.span {x})⊔Ideal.span {y}).map δ.toRingHom)=_
    rw [Ideal.map_sup,Ideal.map_sup,Ideal.map_span,Ideal.map_span,Set.image_singleton,Set.image_singleton]; rfl
  refine ⟨cut ▸ le_sup_left.trans le_sup_left,?_⟩
  have eqn : (Ideal.Quotient.mkₐ ℂ T).comp π=(Algebra.ofId ℂ (A₄ ⧸ T)).comp (aeval (0 : Fin 2 → ℂ)) := by
    apply algHom_ext
    intro k
    simp only [AlgHom.comp_apply,π,fibreCentreFrameIntercepts,aeval_X,Pi.zero_apply,map_zero]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [cut]
    fin_cases k
    · exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
    · exact Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  exact DFunLike.congr_fun eqn

/-- For every full-degree regular affine section with the displayed frame,
a prime surface's Chow form restricts on its entire dual plane to the norm
times its value at infinity. The frame may have arbitrary affine intercepts. -/
theorem fibreCentreFramedSourceNorm (I : Ideal A₅) [I.IsPrime] (P : Pl) (inc : fibreCentreLineIncidence I P)
    (e : ℕ) (degree : P.IsHomogeneous e) (hom : ∀ f∈I,∀ n,homogeneousComponent n f∈I)
    (i : Fin 5) (live : genericPoint I i≠0) (x y : A₅) (B : FibreCentreAffinePlaneFrame i x y)
    (full : fibreCentreSectionHasDegree I i x y e) (reg : fibreCentreCutsRegular (I⊔Ideal.span {X i-1}) [x,y]) :
    let T := fibreCentreAffineSectionIdeal I i x y
    let basis := fibreCentreFrameBasis B
    ∀ u,eval u (aeval (fibreCentreLineRestriction basis) P)=eval (fibreCentrePlaneMinor basis 1 2) P *
      Algebra.norm ℂ (Ideal.Quotient.mk T (fibreCentreCoordinateTest (B.free 0) (B.free 1) u)) := by
  intro T basis
  let δ := TauCeti.dehomogenize (R := ℂ) i
  let J := I.map δ.toRingHom
  let π := fibreCentreFrameIntercepts i x y
  let q := Ideal.Quotient.mk J
  let f := q.comp π.toRingHom
  let _ : Algebra A₂ (A₄ ⧸ J) := f.toAlgebra
  let _ : Module A₂ (A₄ ⧸ J) := f.toAlgebra.toModule
  let _ : J.IsPrime := by
    change (I.map (TauCeti.dehomogenize i).toRingHom).IsPrime
    rw [fibreCentreConeChartIdeal I hom i live]; exact RingHom.ker_isPrime _
  have independent (l : ℂ) : B.dir 1-l • B.dir 0≠0 := by
    intro bad
    have h := sub_eq_zero.mp bad
    have eqn : (-l) • B.dir 0+(1:ℂ) • B.dir 1=0 := by rw [one_smul,h,neg_smul,neg_add_cancel]
    exact one_ne_zero (B.independent _ _ eqn).2
  have genChart (j) := B.affine (i.succAbove j)
  simp only [Fin.insertNth_apply_succAbove] at genChart
  let _ : Module.Finite A₂ (A₄ ⧸ J) := finiteChart J π (B.free 0) (B.free 1)
    (fun j => B.offset (i.succAbove j)) (fun j => B.dir 0 (i.succAbove j)) (fun j => B.dir 1 (i.succAbove j)) genChart
    (fibreCentreChowProjectionIntegral I J P inc e degree π B.offset (i.insertNth 1 X) (B.free 0) (B.free 1)
      (B.dir 0) (B.dir 1) B.affine Ideal.le_comap_map i (by simp) (B.infinity 0) (B.infinity 1) independent
      (frameInfinity B I P inc full.2.2.1))
  obtain ⟨onto,ker⟩ := fibreCentreDehomogenizeKernel i
  have weak := fibreCentreRegularPairMap δ.toRingHom onto I x y (ker ▸ reg)
  have reg' : RingTheory.Sequence.IsWeaklyRegular (A₄ ⧸ J) [algebraMap A₂ (A₄ ⧸ J) (X 1),algebraMap A₂ (A₄ ⧸ J) (X 0)] := by
    change RingTheory.Sequence.IsWeaklyRegular (A₄ ⧸ J) [q (π (X 1)),q (π (X 0))]
    change RingTheory.Sequence.IsWeaklyRegular (A₄ ⧸ J) [q (δ x),q (δ y)] at weak
    simp only [π,fibreCentreFrameIntercepts,aeval_X,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
    exact weak
  obtain ⟨p,hp,free⟩ := fibreCentreProjectionPairFree reg'
  have gen := generated J π (B.free 0) (B.free 1) _ _ _ genChart
  obtain ⟨incl,compat⟩ := frameFibre i x y I
  let sq := Ideal.Quotient.factor (show J≤T from incl)
  let _ : Module.Finite ℂ (A₄ ⧸ T) := full.2.2.2.1
  obtain ⟨bad,finite,div⟩ := fibreCentreLocalPencilDivisor A₂ (A₄ ⧸ J) (A₄ ⧸ T) (aeval (0 : Fin 2 → ℂ)) sq
    (Ideal.Quotient.factor_surjective incl) compat p hp free (q (B.free 0)) (q (B.free 1)) gen
  apply fibreCentreCoordinateNorm P e degree basis T full.2.2.2.2 (B.free 0) (B.free 1) badᶜ finite.infinite_compl
  intro l hl
  let F := fibreCentreChowEliminant P B.offset (B.dir 0) (B.dir 1) l
  have ann := fibreCentreChowEliminantVanishes I J P inc π B.offset (i.insertNth 1 X) (B.free 0) (B.free 1)
    (B.dir 0) (B.dir 1) B.affine Ideal.le_comap_map i (by simp) (B.infinity 0) (B.infinity 1) independent l
  have killed : F.eval₂ f (q (B.free 0+C l*B.free 1))=0 := by
    rw [←Polynomial.hom_eval₂]; exact Ideal.Quotient.eq_zero_iff_mem.mpr ((show J.IsRadical from Ideal.IsPrime.isRadical ‹_›).radical ▸ ann)
  let _ : SMul A₂ (A₄ ⧸ J) := f.toAlgebra.toSMul
  let t := q (B.free 0)+algebraMap ℂ A₂ l • q (B.free 1)
  have label : t=q (B.free 0+C l*B.free 1) := by
    change q (B.free 0)+q (π (C l))*q (B.free 1)=_
    rw [map_add,map_mul,show π (C l)=C l from π.commutes l]
  have divides := div l hl F (by rw [show q (B.free 0)+algebraMap ℂ A₂ l • q (B.free 1)=t from rfl,label]; exact killed)
  have atZero := fibreCentreEliminantAt P basis B.offset (B.dir 0) (B.dir 1) 0 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) l
  change _ ∣ F.map (eval (0 : Fin 2 → ℂ)) at divides
  rw [atZero] at divides
  rw [←show sq t=Ideal.Quotient.mk T (B.free 0+C l*B.free 1) by rw [label]; rfl]
  exact divides

end
end SquareFreeQuintic
