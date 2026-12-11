/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Poles.CurveGeometricPoles

/-! The primitive integral coordinate at the sole geometric zero. -/

@[expose] public section
namespace SquareFreeQuintic
open Polynomial MvPolynomial
noncomputable section

private theorem descendPower (G : MvPolynomial (Fin 2) ℤ) (live : G≠0) (a b : ℤ)
    (primitive : IsCoprime a b) (n : ℕ) (scalar : ℂ)
    (eqn : MvPolynomial.map (Int.castRingHom ℂ) G =
      MvPolynomial.C scalar*(MvPolynomial.C (a:ℂ)*MvPolynomial.X 0+MvPolynomial.C (b:ℂ)*MvPolynomial.X 1)^n) :
    ∃ k : ℤ, k≠0 ∧ G=MvPolynomial.C k*(MvPolynomial.C a*MvPolynomial.X 0+MvPolynomial.C b*MvPolynomial.X 1)^n := by
  obtain ⟨s,t,bez⟩ := primitive
  let φ := Int.castRingHom ℂ
  let k := MvPolynomial.eval ![s,t] G
  have bv : (a:ℂ)*s+(b:ℂ)*t=1 := by exact_mod_cast (show a*s+b*t=1 by linear_combination bez)
  have comp : φ ∘ ![s,t]=![(s:ℂ),(t:ℂ)] := funext fun i => by fin_cases i <;> rfl
  have scale : (k:ℂ)=scalar := by
    change φ (MvPolynomial.eval _ _)=scalar
    rw [MvPolynomial.map_eval,comp,show MvPolynomial.map φ G=_ from eqn]
    simp [bv]
  have id : G=MvPolynomial.C k*(MvPolynomial.C a*MvPolynomial.X 0+MvPolynomial.C b*MvPolynomial.X 1)^n := by
    apply MvPolynomial.map_injective φ Int.cast_injective
    simp only [map_mul,map_pow,map_add,MvPolynomial.map_C,MvPolynomial.map_X]
    change MvPolynomial.map φ G=MvPolynomial.C (k:ℂ)*_
    rwa [scale]
  exact ⟨k,fun dead => live (by simpa [dead] using id),id⟩

/-- The full divisor of zeros is carried by the rational point perpendicular
to the primitive pair (a,b). -/
def curvePrimitivePolePower (G : MvPolynomial (Fin 2) ℤ) (n : ℕ) : Prop :=
  ∃ a b k : ℤ, IsCoprime a b ∧ k≠0 ∧
    G=MvPolynomial.C k*(MvPolynomial.C a*MvPolynomial.X 0+MvPolynomial.C b*MvPolynomial.X 1)^n

/-- A nonzero homogeneous integer form with only one projective zero is an
integer times the full power of a primitive integral linear form. -/
theorem curveSinglePoleForm (G : MvPolynomial (Fin 2) ℤ) (n : ℕ) (hom : G.IsHomogeneous n)
    (live : G≠0) (single : ¬curveTwoGeometricPoles G n) :
    curvePrimitivePolePower G n := by
  classical
  let p : Polynomial ℤ := MvPolynomial.aeval ![Polynomial.X,1] G
  let q := p.map (Int.castRingHom ℚ)
  let f := q.map (algebraMap ℚ ℂ)
  let R := q.rootSet ℂ
  have ip : p.homogenize n=G := homogenize_eq_of_isHomogeneous hom rfl
  have pn : p≠0 := by intro dead; exact live (ip ▸ (by simp [dead]))
  have nq : q≠0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr pn
  have dn : f.natDegree=p.natDegree := by
    dsimp only [f,q]
    rw [natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective,natDegree_map_eq_of_injective Int.cast_injective]
  have degree : p.natDegree≤n := hom.natDegree_aeval_X_one_le
  have splits := IsAlgClosed.splits f
  have card := splits.natDegree_eq_card_roots.symm
  have subs : R.Subsingleton := Set.not_nontrivial_iff.mp (fun h => single (Or.inl h))
  have mem (x : ℂ) : x∈f.roots ↔ x∈R := by simp [R,rootSet,f]
  by_cases empty : ¬R.Nonempty
  · have no : f.roots=0 := Multiset.eq_zero_of_forall_notMem (fun x hx => empty ⟨x,(mem x).mp hx⟩)
    have zero : p.natDegree=0 := by simpa [no,dn] using card.symm
    have power : G=MvPolynomial.C (p.coeff 0)*MvPolynomial.X 1^n := by
      rw [←ip]; nth_rw 1 [eq_C_of_natDegree_eq_zero zero]; exact homogenize_C ..
    refine ⟨0,1,p.coeff 0,isCoprime_one_right,?_,by simpa using power⟩
    exact fun dead => live (by simpa [dead] using power)
  · obtain ⟨x,hx⟩ := not_not.mp empty
    have full : p.natDegree=n := le_antisymm degree (le_of_not_gt fun lt => single (Or.inr ⟨⟨x,hx⟩,lt⟩))
    have count : f.roots.card=n := card.trans (dn.trans full)
    have same : f.roots=Multiset.replicate n x := Multiset.eq_replicate.mpr ⟨count,fun y hy => subs ((mem y).mp hy) hx⟩
    have nn : n≠0 := by
      intro dead
      have y := (mem x).mpr hx
      simp [same,dead] at y
    let z : ℚ := -q.nextCoeff/(q.leadingCoeff*(n:ℚ))
    have zval : (z:ℂ)=x := by
      have trace := splits.nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
      rw [same,Multiset.sum_replicate,nsmul_eq_mul] at trace
      simp only [f,nextCoeff_map_eq,leadingCoeff_map] at trace
      change (q.nextCoeff:ℂ) = -(q.leadingCoeff:ℂ)*((n:ℂ)*x) at trace
      have nz : (q.leadingCoeff:ℂ)≠0 := Rat.cast_ne_zero.mpr (leadingCoeff_ne_zero.mpr nq)
      have nonzero : (n:ℂ)≠0 := Nat.cast_ne_zero.mpr nn
      dsimp only [z]
      push_cast
      apply (div_eq_iff (mul_ne_zero nz nonzero)).mpr
      linear_combination -trace
    let a : ℤ := z.den
    let b := -z.num
    have cop : IsCoprime a b := Int.isCoprime_iff_nat_coprime.mpr (by simpa [a,b] using z.reduced.symm)
    have an : (a:ℂ)≠0 := by dsimp [a]; exact_mod_cast z.den_nz
    have ab : (a:ℂ)*x= -(b:ℂ) := by
      rw [←zval,Rat.cast_def]
      dsimp [a,b]
      push_cast
      field_simp
    have form := homogenize_eq_C_mul_X_pow_mul_prod (p := f) (n := n) (dn.trans full).le card
    rw [same,Multiset.map_replicate,Multiset.prod_replicate,dn,full,Nat.sub_self,pow_zero,mul_one] at form
    have fm : f.homogenize n=MvPolynomial.map (Int.castRingHom ℂ) G := by
      dsimp [f,q]; rw [Polynomial.map_map,show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)=Int.castRingHom ℂ from Subsingleton.elim ..,homogenize_map,ip]
    let g : MvPolynomial (Fin 2) ℂ := MvPolynomial.C (a:ℂ)*MvPolynomial.X 0+MvPolynomial.C (b:ℂ)*MvPolynomial.X 1
    have coincide : MvPolynomial.C (a:ℂ)*(MvPolynomial.X 0-MvPolynomial.C x*MvPolynomial.X 1)=g := by
      dsimp only [g]; rw [mul_sub,←mul_assoc,←MvPolynomial.C_mul,ab,map_neg]; ring
    have shape : MvPolynomial.map (Int.castRingHom ℂ) G=MvPolynomial.C (f.leadingCoeff/(a:ℂ)^n)*g^n := by
      rw [←fm,form,←coincide,mul_pow,←mul_assoc,←map_pow,←MvPolynomial.C_mul,div_mul_cancel₀ _ (pow_ne_zero n an)]
    obtain ⟨k,nonzero,final⟩ := descendPower G live a b cop n _ shape
    exact ⟨a,b,k,cop,nonzero,final⟩

/-- The two Bezout coefficients complete the pole coordinate to a unimodular
parameter change, including integral inverse coordinates. -/
theorem curveSinglePoleCoordinates (a b : ℤ) (primitive : IsCoprime a b) :
    ∃ c d : ℤ, a*d-b*c=1 ∧ ∀ s t : ℤ,
      d*(a*s+b*t)-b*(c*s+d*t)=s ∧ -c*(a*s+b*t)+a*(c*s+d*t)=t := by
  obtain ⟨u,v,one⟩ := primitive
  refine ⟨-v,u,by linear_combination one,fun s t => ⟨?_,?_⟩⟩
  · linear_combination s*one
  · linear_combination t*one

end
end SquareFreeQuintic
