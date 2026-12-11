/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Vertices.CubicVertexTangent
public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Rulings.CubicScrollDifferential
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Vertices.CubicVertexTangent
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Rulings.CubicModelImage
import Mathlib.Tactic

/-! The residual hyperplane used to exclude a tangent coordinate hyperplane on the scroll. -/

@[expose] public section
namespace SquareFreeQuintic
open Matrix
noncomputable section
local notation "V" => Fin 5 → ℂ
local notation "B" => DualNumber ℂ
variable {K : Type} [Field K] [Algebra ℂ K]

private def axis (i : Fin 5) : V := Pi.single i 1

private def scrollPermutation (flip : Bool) : Equiv.Perm (Fin 5) :=
  if flip then cubicModelReverse false else Equiv.refl _

private theorem scrollPermutationTwice (flip : Bool) {R : Type*} (y : Fin 5 → R) :
    (y ∘ scrollPermutation flip) ∘ scrollPermutation flip=y := by
  cases flip
  · rfl
  · exact funext fun i => congrArg y (cubicModelReverse_involutive false i)

private theorem scrollPermutationPoint {R : Type*} [CommRing R] (flip : Bool) (a b s u : R) :
    cubicModelPoint false a b s u ∘ scrollPermutation flip =
      cubicModelPoint false (if flip then b else a) (if flip then a else b) s u := by
  cases flip
  · rfl
  · exact cubicModelReverse_point false a b s u

private theorem scrollPermutationEquations (flip : Bool) (z : V) (eqn : cubicModelEquations false z) :
    cubicModelEquations false (z ∘ scrollPermutation flip) := by
  cases flip
  · exact eqn
  · exact cubicModelReverse_equations false z eqn

private theorem linearOnAxes (f : V →ₗ[ℂ] ℂ) (v : V) : f v=∑ i,f (axis i)*v i := by
  have sum : (∑ i : Fin 5,v i • axis i)=v := by
    funext j
    classical
    simp [Finset.sum_apply,axis,Pi.smul_apply,smul_eq_mul,Pi.single_apply,mul_ite]
  conv_lhs => rw [←sum,map_sum]
  simp only [map_smul,smul_eq_mul,mul_comm]

private theorem scrollFiniteFrame {x : Fin 5 → K} (frame : CubicModelFrame x) (scroll : frame.cone=false)
    (p : V) (onP : fibreCentreOnProjectedSurface x p) :
    ∃ (flip : Bool) (r s u : ℂ), (frame.matrix.mulVec p) ∘ scrollPermutation flip=cubicModelPoint false 1 r s u := by
  have std : cubicModelEquations false (frame.matrix.mulVec p) := scroll ▸ (cubicModelClosedImage frame _).mp onP
  obtain ⟨a,b,s,u,h,rep⟩ := cubicModelPoint_of_equations false _ std
  rcases h with rfl|⟨rfl,rfl⟩
  · exact ⟨false,b,s,u,rep.symm⟩
  · refine ⟨true,0,s,u,?_⟩
    rw [←rep,scrollPermutationPoint]
    rfl

private theorem residualNonproportional (f : V →ₗ[ℂ] ℂ) (r : ℂ)
    (hA : f (axis 0)+f (axis 1)*r=0)
    (hB : f (axis 2)+f (axis 3)*r+f (axis 4)*r^2=0)
    (factorCoeff : ℂ)
    (eqs : ∀ y : V,f (axis 1)*y 0+(f (axis 3)+r*f (axis 4))*y 2+f (axis 4)*y 3=factorCoeff*f y) :
    ∀ y,f y=0 := by
  have at0 : f (axis 1)=factorCoeff*f (axis 0) := by simpa [axis,Pi.single_apply] using eqs (axis 0)
  have at1 : 0=factorCoeff*f (axis 1) := by simpa [axis,Pi.single_apply] using eqs (axis 1)
  have at2 : f (axis 3)+r*f (axis 4)=factorCoeff*f (axis 2) := by simpa [axis,Pi.single_apply] using eqs (axis 2)
  have at3 : f (axis 4)=factorCoeff*f (axis 3) := by simpa [axis,Pi.single_apply] using eqs (axis 3)
  have at4 : 0=factorCoeff*f (axis 4) := by simpa [axis,Pi.single_apply] using eqs (axis 4)
  have vanish : f (axis 1)=0 ∧ f (axis 3)=0 ∧ f (axis 4)=0 := by
    by_cases zero : factorCoeff=0
    · have c4 : f (axis 4)=0 := by simpa [zero] using at3
      exact ⟨by simpa [zero] using at0,by simpa [zero,c4] using at2,c4⟩
    · have c4 := (mul_eq_zero.mp at4.symm).resolve_left zero
      exact ⟨(mul_eq_zero.mp at1.symm).resolve_left zero,
        (mul_eq_zero.mp (at3.symm.trans c4)).resolve_left zero,c4⟩
  have c0 : f (axis 0)=0 := by simpa [vanish.1] using hA
  have c2 : f (axis 2)=0 := by simpa [vanish.2.1,vanish.2.2] using hB
  have all (i : Fin 5) : f (axis i)=0 := by
    fin_cases i <;> first | exact c0 | exact vanish.1 | exact c2 | exact vanish.2.1 | exact vanish.2.2
  intro y
  rw [linearOnAxes]
  simp [all]

/-- In the scroll case a coordinate hyperplane is transverse at every
other coordinate vertex. After the ruling at the vertex is removed, a
tangent hyperplane would give a second linear form on the same four axes. -/
theorem cubicScrollTangentCoordinateNonzero {x : Fin 5 → K} (frame : CubicModelFrame x)
    (scroll : frame.cone=false)
    (vertices : ∀ i : Fin 5,fibreCentreOnProjectedSurface x (Pi.single i 1))
    (noLine : ∀ i j : Fin 5,i≠j → ¬∀ s t : ℂ,fibreCentreOnProjectedSurface x (Pi.single i s+Pi.single j t))
    (p j : Fin 5) (jp : j≠p) :
    ∃ v : cubicVertexTangent x p,v.val.val j≠0 := by
  by_contra! bad
  have affine (w : V) (hw : w∈cubicAffineTangent x (axis p)) : w j=0 := by
    obtain ⟨v,values⟩ := cubicVertexRemoveRadial p (vertices p) w hw
    exact (values j jp).symm ▸ bad v
  obtain ⟨flip,r,s,u,atP⟩ := scrollFiniteFrame frame scroll (axis p) (vertices p)
  let π := scrollPermutation flip
  let P : V →ₗ[ℂ] V := LinearMap.pi fun i => LinearMap.proj (π i)
  let M := frame.matrix
  let A := P.comp M.mulVecLin
  let E := M⁻¹.mulVecLin.comp P
  have forward (z : V) : A z=M.mulVec z ∘ π := rfl
  have back (z : V) : E z=M⁻¹.mulVec (z ∘ π) := rfl
  have mat (z : V) : M.mulVec (E z)=z ∘ π := by
    rw [back]
    simpa only [Algebra.algebraMap_self,RingHom.coe_id,Matrix.map_id] using
      invertRight frame.matrix frame.det_ne (z ∘ π)
  have right (z : V) : A (E z)=z := by
    rw [forward,mat]
    exact scrollPermutationTwice flip z
  have left (z : V) : E (A z)=z := by
    rw [back,forward,scrollPermutationTwice]
    simpa only [Algebra.algebraMap_self,RingHom.coe_id,Matrix.map_id] using
      invertLeft frame.matrix frame.det_ne z
  have toModel (z : V) (onZ : fibreCentreOnProjectedSurface x z) : cubicModelEquations false (A z) :=
    scrollPermutationEquations flip _ (scroll ▸ (cubicModelClosedImage frame _).mp onZ)
  have ofModel (z : V) (h : cubicModelEquations false (A z)) : fibreCentreOnProjectedSurface x z := by
    apply (cubicModelClosedImage frame z).mpr
    rw [scroll]
    have eq := scrollPermutationEquations flip (A z) h
    rwa [forward,scrollPermutationTwice] at eq
  let f : V →ₗ[ℂ] ℂ := (LinearMap.proj j).comp E
  let c (i : Fin 5) := f (axis i)
  have value (w : V) : f w=c 0*w 0+c 1*w 1+c 2*w 2+c 3*w 3+c 4*w 4 := by
    rw [linearOnAxes,Fin.sum_univ_five]
  have fa (i : Fin 5) : f (A (axis i))=axis i j := by
    change E (A (axis i)) j=axis i j
    rw [left]
  have velocity (v : Fin 3 → ℂ) : f (cubicScrollVelocity r s u v)=0 := by
    let w := cubicScrollVelocity r s u v
    let t : B := ⟨r,v 1⟩
    let a : B := ⟨s,v 0⟩
    let b : B := ⟨u,v 2⟩
    have eq := congrArg (fun y : Fin 5 → B => y ∘ π) (cubicScrollDualPoint r s u v)
    change cubicModelPoint false (1:B) t a b ∘ scrollPermutation flip =
      cubicDualPoint (cubicModelPoint false 1 r s u ∘ π) (w ∘ π) at eq
    have old : cubicModelPoint false 1 r s u ∘ π=M.mulVec (axis p) := by
      rw [←atP]
      exact scrollPermutationTwice flip _
    rw [scrollPermutationPoint,old,←mat w] at eq
    have vel := cubicTangentOfModelPoint frame (axis p) (E w) (vertices p)
      (if flip then t else 1) (if flip then 1 else t) a b (by rw [scroll]; exact eq)
    exact affine _ vel
  have hA : c 0+c 1*r=0 := by
    have z := velocity ![1,0,0]
    rw [value] at z
    simpa [cubicScrollVelocity] using z
  have hB : c 2+c 3*r+c 4*r^2=0 := by
    have z := velocity ![0,0,1]
    rw [value] at z
    simpa [cubicScrollVelocity] using z
  have hT : s*c 1+u*c 3+2*u*r*c 4=0 := by
    have z := velocity ![0,1,0]
    rw [value] at z
    simp [cubicScrollVelocity] at z
    linear_combination z
  let G : V →ₗ[ℂ] ℂ := c 1 • LinearMap.proj 0+(c 3+r*c 4) • LinearMap.proj 2+c 4 • LinearMap.proj 3
  have gValue (z : V) : G z=c 1*z 0+(c 3+r*c 4)*z 2+c 4*z 3 := by
    simp [G,smul_eq_mul]
  have gP : G (A (axis p))=0 := by
    rw [forward,atP,gValue]
    simp [cubicModelPoint]
    linear_combination hT
  have factor (r' s' u' : ℂ) : f (cubicModelPoint false 1 r' s' u')=
      (r'-r)*G (cubicModelPoint false 1 r' s' u') := by
    rw [value,gValue]
    simp [cubicModelPoint]
    linear_combination s'*hA+u'*hB
  have gAxis (i : Fin 5) (ij : i≠j) : G (A (axis i))=0 := by
    by_cases ip : i=p
    · subst i
      exact gP
    obtain ⟨a,b,s',u',normal,rep⟩ := cubicModelPoint_of_equations false _ (toModel (axis i) (vertices i))
    rcases normal with rfl|⟨rfl,rfl⟩
    · have apart : b≠r := by
        intro br
        rw [br] at rep
        apply noLine p i (Ne.symm ip)
        intro v w
        rw [←smulAxis p v,←smulAxis i w]
        apply ofModel
        rw [map_add,map_smul,map_smul]
        change cubicModelEquations false (v • A (axis p)+w • A (axis i))
        rw [show A (axis p)=cubicModelPoint false 1 r s u from atP,←rep]
        have eq : v • cubicModelPoint false 1 r s u+w • cubicModelPoint false 1 r s' u'=
            cubicModelPoint false 1 r (v*s+w*s') (v*u+w*u') := by
          funext k
          fin_cases k <;> simp [cubicModelPoint,Pi.add_apply,smul_eq_mul] <;> ring
        rw [eq]
        exact cubicModelPoint_equations ..
      have zero : f (A (axis i))=0 := by rw [fa]; exact Pi.single_eq_of_ne ij.symm 1
      have z := factor b s' u'
      rw [rep,zero] at z
      exact (mul_eq_zero.mp z.symm).resolve_left (sub_ne_zero.mpr apart)
    · rw [←rep,gValue]
      simp [cubicModelPoint]
  let factorCoeff := G (A (axis j))
  have proportional (y : V) : G y=factorCoeff*f y := by
    have eq := linearOnAxes (G.comp A) (E y)
    change G (A (E y))=∑ i,G (A (axis i))*(E y) i at eq
    rw [right] at eq
    rw [eq,Finset.sum_eq_single j]
    · rfl
    · exact fun i _ hij => by rw [gAxis i hij,zero_mul]
    · simp
  have impossible := residualNonproportional f r hA hB factorCoeff (fun y => (gValue y).symm.trans (proportional y))
    (A (axis j))
  rw [fa] at impossible
  simp [axis] at impossible

end
end SquareFreeQuintic
