/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Cofactor.CofactorFibreRing
public import Mathlib.RingTheory.MvPolynomial.Ideal

/-! The prime fibre over the function field of a projected base surface. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section

/-- The affine pencil parameter from the first two products when both
projective pivots are zero and the zeroth product is one. -/
def fibreBoundaryFibreParameter {F : Type} [Field F] (θ : Fin 5 → F) (c : Fin 4 → F) (h : ℕ) :
    MvPolynomial (Fin 4) F :=
  C (θ 0-θ 1)⁻¹*(C (c 0)*X 0^h-1)

/-- Equations in the four actual opposite affine coordinates over the
base field, after eliminating the pencil parameter using its first row. -/
def fibreBoundaryGenericFibreIdeal {F : Type} [Field F] (θ : Fin 5 → F) (c : Fin 4 → F) (h : ℕ) :
    Ideal (MvPolynomial (Fin 4) F) :=
  let t := fibreBoundaryFibreParameter θ c h
  Ideal.span (Set.range fun i => X i^h - C (c i)⁻¹*(1+C (θ 0-θ i.succ)*t))

private theorem linearGraphPrime {R σ : Type} [CommRing R] [IsDomain R] (v : σ → R) :
    (Ideal.span (Set.range fun i => X i-C (v i) : Set (MvPolynomial σ R))).IsPrime := by
  let I := Ideal.span (Set.range fun i => X i-C (v i))
  let q := Ideal.Quotient.mk I
  let f := eval v
  have x (i) : q (X i)=q (C (v i)) := Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_range_self i))
  have same : q=(q.comp C).comp f := by
    apply ringHom_ext
    · intro t; simp [f]
    · intro i; simpa [f] using x i
  have exactKer : I=RingHom.ker f := by
    refine le_antisymm (Ideal.span_le.mpr ?_) ?_
    · rintro _ ⟨i,rfl⟩
      simp [RingHom.mem_ker,f]
    · intro z hz
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change q z=0
      rw [same]
      change q (C (f z))=0
      rw [show f z=0 from hz,map_zero,map_zero]
  rw [show Ideal.span _=I from rfl,exactKer]
  exact RingHom.ker_isPrime _

/-- In the actual four opposite coordinates the three generic fibre
relations have a prime ideal. This holds for the linear fibre and for
the degree-sixteen square-root cover, including its affine branch values. -/
theorem fibreBoundaryGenericFibrePrime {F : Type} [Field F] [CharZero F]
    (θ : Fin 5 → F) (distinct : Function.Injective θ) (c : Fin 4 → F) (units : ∀ i,c i≠0)
    (h : ℕ) (degree : h=1 ∨ h=2) : (fibreBoundaryGenericFibreIdeal θ c h).IsPrime := by
  let R := MvPolynomial (Fin 4) F
  let A := MvPolynomial (Fin 4) (Polynomial F)
  let t := fibreBoundaryFibreParameter θ c h
  let b (i : Fin 4) : Polynomial F := Polynomial.C (c i)⁻¹*(1+Polynomial.C (θ 0-θ i.succ)*Polynomial.X)
  let J : Ideal A := Ideal.span (Set.range fun i => X i^h-C (b i))
  have prime : J.IsPrime := by
    rcases degree with rfl|rfl
    · simpa only [J,pow_one] using linearGraphPrime b
    · exact cofactorAffineFibrePrime θ distinct c units
  let I := fibreBoundaryGenericFibreIdeal θ c h
  let q := Ideal.Quotient.mk J
  let g : R →+* A := MvPolynomial.map Polynomial.C
  let φ : R →+* (A ⧸ J) := q.comp g
  have row (i : Fin 4) : q (X i)^h=q (C (b i)) := by
    rw [←map_pow]
    exact Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_range_self i))
  let k := (q.comp C).comp Polynomial.C
  let u := q (C Polynomial.X)
  have rhs (i : Fin 4) : q (C (b i))=k (c i)⁻¹*(1+k (θ 0-θ i.succ)*u) := by
    simp [b,k,u]
  have val (i : Fin 4) : φ (X i)=q (X i) := by change q (MvPolynomial.map Polynomial.C (X i))=_; rw [MvPolynomial.map_X]
  have const (v : F) : φ (C v)=k v := by change q (MvPolynomial.map Polynomial.C (C v))=_; rw [MvPolynomial.map_C]; rfl
  have nden : θ 0-θ 1≠0 := sub_ne_zero.mpr (distinct.ne (by decide))
  have parameter : φ t=u := by
    have den : k (θ 0-θ 1)⁻¹*k (θ 0-θ 1)=1 := by rw [←map_mul,inv_mul_cancel₀ nden,map_one]
    have unit : k (c 0)*k (c 0)⁻¹=1 := by rw [←map_mul,mul_inv_cancel₀ (units _),map_one]
    simp only [t,fibreBoundaryFibreParameter,map_mul,map_sub,map_pow,map_one,const,val,row,rhs]
    rw [←map_sub k]
    change k (θ 0-θ 1)⁻¹*(k (c 0)*(k (c 0)⁻¹*(1+k (θ 0-θ 1)*u))-1)=u
    linear_combination (k (θ 0-θ 1)⁻¹*(1+k (θ 0-θ 1)*u))*unit+u*den
  have inside : I≤RingHom.ker φ := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change φ (X i^h-C (c i)⁻¹*(1+C (θ 0-θ i.succ)*t))=0
    simp only [map_sub,map_pow,val,map_mul,map_add,map_one,const,parameter,row,rhs,sub_self]
  let ev := Polynomial.eval₂RingHom (C : F →+* R) t
  let back : A →+* R := eval₂Hom ev (fun i => X i)
  have left : back.comp g=RingHom.id R := by
    apply ringHom_ext
    · intro v
      change back (MvPolynomial.map Polynomial.C (C v))=C v
      rw [MvPolynomial.map_C,show back (C (Polynomial.C v))=ev (Polynomial.C v) from eval₂Hom_C ..]; exact Polynomial.eval₂_C ..
    · intro i
      change back (MvPolynomial.map Polynomial.C (X i))=X i
      rw [MvPolynomial.map_X]; exact eval₂Hom_X' ..
  have lift : J ≤ RingHom.ker ((Ideal.Quotient.mk I).comp back) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    have rel : X i^h-C (c i)⁻¹*(1+C (θ 0-θ i.succ)*t)∈I := Ideal.subset_span (Set.mem_range_self i)
    change back (X i^h-C (b i))∈I
    rw [map_sub,map_pow,show back (X i)=X i from eval₂Hom_X' ..,show back (C (b i))=ev (b i) from eval₂Hom_C ..]
    simpa only [b,map_mul,map_add,map_one,ev,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,Polynomial.eval₂_X] using rel
  have kernel : I=RingHom.ker φ := le_antisymm inside (fun v hv => by
    have inJ : g v∈J := Ideal.Quotient.eq_zero_iff_mem.mp hv
    have zero := lift inJ
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have same : back (g v)=v := DFunLike.congr_fun left v
    change Ideal.Quotient.mk I (back (g v))=0 at zero
    rwa [same] at zero)
  change I.IsPrime
  rw [kernel]
  exact RingHom.ker_isPrime _

end
end SquareFreeQuintic
