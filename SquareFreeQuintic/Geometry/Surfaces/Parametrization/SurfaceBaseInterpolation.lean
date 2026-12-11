/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Parametrization.SurfaceBaseLength
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Tactic

/-! Interpolation in the product of the five local jet algebras on the parameter surface. -/

@[expose] public section
namespace SquareFreeQuintic
universe u v
open MvPolynomial
noncomputable section

/-- The quotient by the product of the two local base ideals at one point. -/
abbrev diagonalJetAlgebra (k : Type*) [Field k] (l s : ℕ) :=
  MvPolynomial (Fin 2) k ⧸
    ((Ideal.span {X 0,X 1})^l * (Ideal.span {X 0,(X 1)^2})^s : Ideal (MvPolynomial (Fin 2) k))

private def jetCoord (k : Type*) [Field k] (l s : ℕ) (i : Fin 2) : diagonalJetAlgebra k l s :=
  Ideal.Quotient.mk _ (X i)

private theorem twoMonomial {k : Type*} [Field k] (e : Fin 2 →₀ ℕ) (c : k) :
    monomial e c = c • ((X 0 : MvPolynomial (Fin 2) k)^(e 0) * (X 1)^(e 1)) := by
  have eqn : Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) = e := by
    ext i
    fin_cases i <;> simp
  simp [X_pow_eq_monomial,monomial_mul_monomial,eqn,← map_smul]

private theorem jetZero (k : Type*) [Field k] (l s a b : ℕ) :
    jetCoord k l s 0 ^ a * jetCoord k l s 1 ^ b = 0 ↔ diagonalBaseThreshold l s a ≤ b := by
  let R := MvPolynomial (Fin 2) k
  let e := Finsupp.single (0:Fin 2) a + Finsupp.single 1 b
  have e₀ : e 0 = a := by simp [e]
  have e₁ : e 1 = b := by simp [e]
  have poly : (X 0 : R)^a * (X 1)^b = monomial e 1 := by
    simp [X_pow_eq_monomial,monomial_mul_monomial,e]
  unfold jetCoord
  rw [← map_pow,← map_pow,← map_mul,Ideal.Quotient.eq_zero_iff_mem]
  rw [show ((X 0 : R)^a*(X 1)^b ∈ _) ↔ _ from diagonalBaseIdealMembership l s _,poly]
  simp [e₀,e₁]

/-- A monomial below the staircase at one point gives, by reversing its
exponents in the indicated rectangle, a vanishing monomial at a second point. -/
theorem diagonalJetOpposite (l s a b : ℕ) (live : b < diagonalBaseThreshold l s a) :
    a ≤ l+s ∧ b ≤ l+2*s ∧ diagonalBaseThreshold l s (l+s-a) ≤ l+2*s-b := by
  unfold diagonalBaseThreshold at *
  omega

/-- On the rectangle of bidegree (l+4s,4l+2s) the five local jet conditions
are independent. Each local chart normalizes a second pair of forms to one.
The other three points are killed by the product of s-th powers of q and l-th powers of u, which is a unit in the target chart. -/
theorem diagonalFiveJetInterpolation {k : Type u} {R : Type v} [Field k] [CommRing R] [Algebra k R]
    (l s : ℕ) (q u : Fin 5 → R) (S : Submodule k R)
    (box : ∀ a b : Fin 5 → ℕ, (∑ h, a h) = l+4*s → (∑ h, b h) = 4*l+2*s →
      (∏ h, q h^(a h)*u h^(b h)) ∈ S)
    (f : Fin 5 → R →ₐ[k] diagonalJetAlgebra k l s)
    (own : ∀ i, f i (q i) = Ideal.Quotient.mk _ (X 0) ∧ f i (u i) = Ideal.Quotient.mk _ (X 1))
    (normal : ∀ i, ∃ j ≠ i, f i (q j) = 1 ∧ f i (u j) = 1)
    (units : ∀ i h, h ≠ i → IsUnit (f i (q h)) ∧ IsUnit (f i (u h))) :
    ∀ w : Fin 5 → diagonalJetAlgebra k l s, ∃ P ∈ S, ∀ i, f i P = w i := by
  classical
  let F : R →ₗ[k] (Fin 5 → diagonalJetAlgebra k l s) := LinearMap.pi fun i => (f i).toLinearMap
  let V := S.map F
  have supported (i : Fin 5) (z : diagonalJetAlgebra k l s) : Pi.single i z ∈ V := by
    obtain ⟨j,ne,qj,uj⟩ := normal i
    let other := (Finset.univ.erase i).erase j
    have card : other.card = 3 := by simp [other,Finset.card_erase_of_mem,ne]
    have part {M : Type u} [CommMonoid M] (g : Fin 5 → M) :
        (∏ h, g h) = g i * g j * ∏ h ∈ other, g h := by
      rw [mul_assoc,Finset.mul_prod_erase _ _ (Finset.mem_erase_of_ne_of_mem ne (Finset.mem_univ j)),
        Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have total (e : Fin 5 → ℕ) :
        (∑ h, e h) = e i + e j + ∑ h ∈ other, e h := by
      rw [add_assoc,Finset.add_sum_erase _ e (Finset.mem_erase_of_ne_of_mem ne (Finset.mem_univ j)),
        Finset.add_sum_erase _ e (Finset.mem_univ i)]
    let c := ∏ h ∈ other, f i (q h)^s * f i (u h)^l
    have cn : IsUnit c := IsUnit.prod_iff.mpr fun h hh => by
      have un := units i h (Finset.mem_erase.mp (Finset.mem_erase.mp hh).2).1
      exact (un.1.pow s).mul (un.2.pow l)
    have liftMonomial (a b : ℕ) :
        Pi.single i (c*(jetCoord k l s 0^a * jetCoord k l s 1^b)) ∈ V := by
      by_cases live : b < diagonalBaseThreshold l s a
      swap
      · simp [(jetZero k l s a b).mpr (Nat.le_of_not_gt live)]
      obtain ⟨ha,hb,op⟩ := diagonalJetOpposite l s a b live
      let ex (a top pad : ℕ) (h : Fin 5) := if h = i then a else if h = j then top-a else pad
      have exsum (a top pad : ℕ) (le : a ≤ top) : (∑ h, ex a top pad h) = top+3*pad := by
        rw [total]
        have const (h) (hh : h ∈ other) : ex a top pad h = pad := by
          obtain ⟨hj,mem⟩ := Finset.mem_erase.mp hh
          simp [ex,hj,(Finset.mem_erase.mp mem).1]
        rw [Finset.sum_congr rfl const,Finset.sum_const,card]
        simp [ex,ne]; omega
      let a' := ex a (l+s) s
      let b' := ex b (l+2*s) l
      let P := ∏ h, q h^(a' h)*u h^(b' h)
      refine ⟨P,box a' b' (by dsimp [a']; rw [exsum _ _ _ ha]; omega)
        (by dsimp [b']; rw [exsum _ _ _ hb]; omega),funext fun t => ?_⟩
      change f t P = (Pi.single i (c*(jetCoord k l s 0^a*jetCoord k l s 1^b)) : Fin 5 → diagonalJetAlgebra k l s) t
      simp only [P,map_prod,map_mul,map_pow]
      by_cases eqn : t = i
      · subst t
        rw [Pi.single_eq_same,part]
        have rest (h) (hh : h ∈ other) : f i (q h)^a' h * f i (u h)^b' h = f i (q h)^s * f i (u h)^l := by
          obtain ⟨hj,mem⟩ := Finset.mem_erase.mp hh
          simp [a',b',ex,hj,(Finset.mem_erase.mp mem).1]
        rw [Finset.prod_congr rfl rest]
        simp only [a',b',ex,ite_eq_left rfl,ite_eq_right ne,qj,uj,one_pow,mul_one]
        rw [(own i).1,(own i).2,mul_comm]
        rfl
      · rw [Pi.single_eq_of_ne eqn]
        apply Finset.prod_eq_zero (Finset.mem_univ t)
        rw [(own t).1,(own t).2]
        apply (jetZero k l s _ _).mpr
        by_cases tj : t = j
        · simpa [a',b',ex,eqn,tj,ne] using op
        · simp [a',b',ex,eqn,tj,diagonalBaseThreshold]
    have liftAll (v : diagonalJetAlgebra k l s) : Pi.single i (c*v) ∈ V := by
      obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective v
      induction p using MvPolynomial.induction_on' with
      | add p q hp hq => simpa [mul_add,Pi.single_add] using V.add_mem hp hq
      | monomial e a =>
        have lift := V.smul_mem a (liftMonomial (e 0) (e 1))
        let g := Ideal.Quotient.mkₐ k ((Ideal.span {X 0,X 1})^l * (Ideal.span {X 0,(X 1)^2})^s :
          Ideal (MvPolynomial (Fin 2) k))
        change Pi.single i (c * g (monomial e a)) ∈ V
        rw [twoMonomial,map_smul,map_mul,map_pow,map_pow,mul_smul_comm]
        rw [show g (X 0) = jetCoord k l s 0 from rfl,show g (X 1) = jetCoord k l s 1 from rfl,Pi.single_smul]
        exact lift
    obtain ⟨d,hd⟩ := cn.exists_right_inv
    simpa only [← mul_assoc,hd,one_mul] using liftAll (d*z)
  intro w
  have h : w ∈ V := by
    simpa only [Finset.univ_sum_single] using V.sum_mem (fun i (_ : i ∈ Finset.univ) => supported i (w i))
  obtain ⟨P,hP,eqn⟩ := h
  exact ⟨P,hP,fun i => congrFun eqn i⟩

/-- Homogeneous parameter coordinates in the order N,L,V,U. -/
def diagonalParameterForms {k : Type*} [Field k] (θ A B : Fin 5 → k) :
    (Fin 5 → MvPolynomial (Fin 4) k) × (Fin 5 → MvPolynomial (Fin 4) k) :=
  (fun i => X 0-C (θ i)*X 1,fun i => C (A i)*X 2+C (B i)*X 3)

/-- Affine charts at the actual projective base points. At point i choose a
distinct j and set qⱼ=uⱼ=1, qᵢ=x, uᵢ=y. Every other form has invertible
constant term in the corresponding local jet algebra. -/
theorem diagonalJetCharts {k : Type*} [Field k] (θ A B : Fin 5 → k) (hθ : Function.Injective θ)
    (det : ∀ i j, i ≠ j → A i*B j-A j*B i ≠ 0) (l s : ℕ) :
    let P := diagonalParameterForms θ A B
    ∃ f : Fin 5 → MvPolynomial (Fin 4) k →ₐ[k] diagonalJetAlgebra k l s,
      (∀ i, f i (P.1 i) = Ideal.Quotient.mk _ (X 0) ∧ f i (P.2 i) = Ideal.Quotient.mk _ (X 1)) ∧
      (∀ i, ∃ j ≠ i, f i (P.1 j) = 1 ∧ f i (P.2 j) = 1) ∧
      (∀ i h, h ≠ i → IsUnit (f i (P.1 h)) ∧ IsUnit (f i (P.2 h))) := by
  classical
  intro P
  let Q := diagonalJetAlgebra k l s
  let c := algebraMap k Q
  let x := jetCoord k l s 0
  let y := jetCoord k l s 1
  have nx : IsNilpotent x := ⟨l+s,by simpa [x] using ((jetZero k l s (l+s) 0).mpr (by unfold diagonalBaseThreshold; omega))⟩
  have ny : IsNilpotent y := ⟨l+2*s,by simpa [y] using ((jetZero k l s 0 (l+2*s)).mpr (by unfold diagonalBaseThreshold; omega))⟩
  have chart (i : Fin 5) : ∃ g : MvPolynomial (Fin 4) k →ₐ[k] Q,
      (g (P.1 i) = x ∧ g (P.2 i) = y) ∧ (∃ j ≠ i, g (P.1 j) = 1 ∧ g (P.2 j) = 1) ∧
      (∀ h ≠ i, IsUnit (g (P.1 h)) ∧ IsUnit (g (P.2 h))) := by
    obtain ⟨j,ne⟩ := exists_ne i
    let d := θ j-θ i
    let e := A i*B j-A j*B i
    have dn : d ≠ 0 := sub_ne_zero.mpr (hθ.ne ne)
    have en : e ≠ 0 := det i j ne.symm
    let g := aeval (R := k) ![c d⁻¹*(c (θ j)*x-c (θ i)), c d⁻¹*(x-1),
      c e⁻¹*(c (B j)*y-c (B i)), c e⁻¹*(c (A i)-c (A j)*y)]
    have fq (h : Fin 5) : g (P.1 h) = c ((θ j-θ h)/d)*x + c ((θ h-θ i)/d) := by
      simp [P,diagonalParameterForms,g,c,div_eq_mul_inv]; ring
    have fu (h : Fin 5) : g (P.2 h) = c ((A h*B j-A j*B h)/e)*y + c ((A i*B h-A h*B i)/e) := by
      simp [P,diagonalParameterForms,g,c,div_eq_mul_inv]; ring
    refine ⟨g,⟨?_,?_⟩,⟨j,ne,?_,?_⟩,fun h nh => ?_⟩
    · rw [fq]; simp [show θ j-θ i = d from rfl,dn]
    · rw [fu]; simp [show A i*B j-A j*B i = e from rfl,en]
    · rw [fq]; simp [show θ j-θ i = d from rfl,dn]
    · rw [fu]; simp [show A i*B j-A j*B i = e from rfl,en]
    · rw [fq,fu]
      constructor
      · exact ((Commute.all _ x).isNilpotent_mul_left nx).isUnit_add_right_of_commute
          ((isUnit_iff_ne_zero.mpr (div_ne_zero (sub_ne_zero.mpr (hθ.ne nh)) dn)).map c) (.all ..)
      · exact ((Commute.all _ y).isNilpotent_mul_left ny).isUnit_add_right_of_commute
          ((isUnit_iff_ne_zero.mpr (div_ne_zero (det i h nh.symm) en)).map c) (.all ..)
  choose f hf using chart
  exact ⟨f,fun i => (hf i).1,fun i => (hf i).2.1,fun i => (hf i).2.2⟩

def diagonalParameterWeights : Fin 4 → ℕ × ℕ := ![(1,0),(1,0),(0,1),(0,1)]

/-- Homogeneous forms of bidegree (p,q) in the two pairs of parameter coordinates. -/
def diagonalParameterBox (k : Type*) [Field k] (p q : ℕ) :=
  weightedHomogeneousSubmodule k diagonalParameterWeights (p,q)

private theorem boxCoordinates {k : Type*} [Field k] (p q : ℕ) :
    ∃ f : diagonalParameterBox k p q →ₗ[k] (Fin (p+1) × Fin (q+1) → k), Function.Injective f := by
  let exp (z : Fin (p+1) × Fin (q+1)) : Fin 4 →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm ![z.1.val,p-z.1.val,z.2.val,q-z.2.val]
  let f := (LinearMap.pi fun z => MvPolynomial.lcoeff k (exp z)).domRestrict (diagonalParameterBox k p q)
  refine ⟨f,?_⟩
  apply (injective_iff_map_eq_zero f).mpr
  intro P hz
  apply Subtype.ext
  ext d
  by_contra bad
  have live : P.val.coeff d ≠ 0 := by simpa using bad
  have wt := (show P.val.IsWeightedHomogeneous diagonalParameterWeights (p,q) from P.property) live
  rw [Finsupp.weight_eq_sum] at wt
  have dp := congrArg Prod.fst wt
  have dq := congrArg Prod.snd wt
  simp [diagonalParameterWeights,Fin.sum_univ_four] at dp dq
  let z : Fin (p+1) × Fin (q+1) := (⟨d 0,by omega⟩,⟨d 2,by omega⟩)
  have ez : exp z = d := by
    ext i
    fin_cases i <;> simp [exp,z] <;> omega
  have zero := congrFun hz z
  change P.val.coeff (exp z) = 0 at zero
  exact live (ez ▸ zero)

instance diagonalParameterBoxFinite {k : Type*} [Field k] (p q : ℕ) :
    Module.Finite k (diagonalParameterBox k p q) :=
  Module.Finite.of_injective (boxCoordinates p q).choose (boxCoordinates p q).choose_spec

private theorem boxRank (k : Type*) [Field k] (p q : ℕ) :
    Module.finrank k (diagonalParameterBox k p q) ≤ (p+1)*(q+1) := by
  obtain ⟨f,fi⟩ := boxCoordinates (k := k) p q
  simpa using f.finrank_le_finrank_of_injective fi

private theorem parameterMonomialBox {k : Type*} [Field k] (θ A B : Fin 5 → k)
    (a b : Fin 5 → ℕ) :
    let P := diagonalParameterForms θ A B
    (∏ i, P.1 i^(a i)*P.2 i^(b i)) ∈ diagonalParameterBox k (∑ i, a i) (∑ i, b i) := by
  intro P
  have xn := isWeightedHomogeneous_X (R := k) diagonalParameterWeights
  have qh (i) : (P.1 i).IsWeightedHomogeneous diagonalParameterWeights (1,0) :=
    (xn 0).sub ((xn 1).C_mul (θ i))
  have uh (i) : (P.2 i).IsWeightedHomogeneous diagonalParameterWeights (0,1) :=
    ((xn 2).C_mul (A i)).add ((xn 3).C_mul (B i))
  have terms (i : Fin 5) : (P.1 i^(a i)*P.2 i^(b i)).IsWeightedHomogeneous diagonalParameterWeights (a i,b i) := by
    simpa using ((qh i).pow (a i)).mul ((uh i).pow (b i))
  have total : (∑ i, (a i,b i)) = (∑ i, a i, ∑ i, b i) := by simp [Fin.sum_univ_five]
  change IsWeightedHomogeneous diagonalParameterWeights _ _
  rw [← total]
  exact IsWeightedHomogeneous.prod _ _ _ (fun i _ => terms i)

/-- Every local chart kills the given coordinate products in bidegree (l,s).
The two ideals of coordinate sections map into (x,y) and (x,y²). -/
theorem diagonalJetProductsVanish {k R : Type*} [Field k] [CommRing R] [Algebra k R]
    (l s : ℕ) (q u : Fin 5 → R) (f : R →ₐ[k] diagonalJetAlgebra k l s) (t : Fin 5)
    (ownQ : f (q t) = Ideal.Quotient.mk _ (X 0)) (ownU : f (u t) = Ideal.Quotient.mk _ (X 1))
    (a b : Fin 5 → ℕ) (la : ∑ i, a i = l) (sb : ∑ i, b i = s) :
    f (∏ i, (q i * ∏ h ∈ Finset.univ.erase i, u h)^a i *
      ((u i)^2 * ∏ h ∈ Finset.univ.erase i, q h)^b i) = 0 := by
  classical
  let J₁ : Ideal (MvPolynomial (Fin 2) k) := Ideal.span {X 0,X 1}
  let J₂ : Ideal (MvPolynomial (Fin 2) k) := Ideal.span {X 0,(X 1)^2}
  let g := Ideal.Quotient.mk (J₁^l*J₂^s)
  let I := J₁.map g
  let J := J₂.map g
  have zero : I^l*J^s = ⊥ := by
    change (J₁.map g)^l*(J₂.map g)^s = ⊥
    rw [← Ideal.map_pow,← Ideal.map_pow,← Ideal.map_mul]; exact Ideal.map_quotient_self _
  have q₁ : f (q t) ∈ I := ownQ ▸ Ideal.mem_map_of_mem g (Ideal.subset_span (Set.mem_insert _ _))
  have u₁ : f (u t) ∈ I := ownU ▸ Ideal.mem_map_of_mem g (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  have q₂ : f (q t) ∈ J := ownQ ▸ Ideal.mem_map_of_mem g (Ideal.subset_span (Set.mem_insert _ _))
  have u₂ : f (u t)^2 ∈ J := by
    rw [ownU,← map_pow]; exact Ideal.mem_map_of_mem g (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  have mem (i) : f (q i * ∏ h ∈ Finset.univ.erase i, u h) ∈ I ∧
      f ((u i)^2 * ∏ h ∈ Finset.univ.erase i, q h) ∈ J := by
    simp only [map_mul,map_pow,map_prod]
    by_cases eqn : i = t
    · subst i; exact ⟨I.mul_mem_right _ q₁,J.mul_mem_right _ u₂⟩
    · have ht := Finset.mem_erase_of_ne_of_mem (Ne.symm eqn) (Finset.mem_univ t)
      rw [← Finset.mul_prod_erase _ (fun h => f (u h)) ht,← Finset.mul_prod_erase _ (fun h => f (q h)) ht]
      exact ⟨I.mul_mem_left _ (I.mul_mem_right _ u₁),J.mul_mem_left _ (J.mul_mem_right _ q₂)⟩
  have all := Ideal.prod_mem_prod (s := Finset.univ) (fun i _ =>
    Ideal.mul_mem_mul (Ideal.pow_mem_pow (mem i).1 (a i)) (Ideal.pow_mem_pow (mem i).2 (b i)))
  simp only [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,la,sb,zero,Submodule.mem_bot] at all
  simpa only [map_prod,map_mul,map_pow,Finset.prod_mul_distrib] using all

private theorem sectionsInBox {k : Type*} [Field k] (θ A B : Fin 5 → k)
    (a b : Fin 5 → ℕ) (l s : ℕ) (la : ∑ i, a i = l) (sb : ∑ i, b i = s) :
    let P := diagonalParameterForms θ A B
    (∏ i, (P.1 i * ∏ h ∈ Finset.univ.erase i, P.2 h)^a i *
      (P.2 i^2 * ∏ h ∈ Finset.univ.erase i, P.1 h)^b i) ∈ diagonalParameterBox k (l+4*s) (4*l+2*s) := by
  intro P
  have xn := isWeightedHomogeneous_X (R := k) diagonalParameterWeights
  have qh (i) : (P.1 i).IsWeightedHomogeneous diagonalParameterWeights (1,0) :=
    (xn 0).sub ((xn 1).C_mul (θ i))
  have uh (i) : (P.2 i).IsWeightedHomogeneous diagonalParameterWeights (0,1) :=
    ((xn 2).C_mul (A i)).add ((xn 3).C_mul (B i))
  have omittedProduct (v : Fin 5 → MvPolynomial (Fin 4) k) (p : ℕ × ℕ)
      (hom : ∀ j, (v j).IsWeightedHomogeneous diagonalParameterWeights p) (i : Fin 5) :
      (∏ j ∈ Finset.univ.erase i, v j).IsWeightedHomogeneous diagonalParameterWeights (4 • p) := by
    simpa using IsWeightedHomogeneous.prod (Finset.univ.erase i) v (fun _ => p) (fun j _ => hom j)
  have total : (∑ i, (a i • ((1,0) + 4 • (0,1)) + b i • (2 • (0,1)+(4:ℕ) • (1,0)) : ℕ × ℕ)) =
      (l+4*s,4*l+2*s) := by
    rw [← la,← sb]
    simp [Fin.sum_univ_five,Prod.mk_add_mk,Prod.smul_mk]
    constructor <;> ring
  change IsWeightedHomogeneous diagonalParameterWeights _ _
  rw [← total]
  apply IsWeightedHomogeneous.prod
  exact fun i _ => (((qh i).mul (omittedProduct _ _ uh i)).pow _).mul ((((uh i).pow 2).mul (omittedProduct _ _ qh i)).pow _)

/-- An ambient subspace containing every product of the prescribed sections
and satisfying all five independent jet constraints in the rectangle. -/
theorem diagonalParameterKernelBound {k : Type*} [Field k] (θ A B : Fin 5 → k)
    (hθ : Function.Injective θ) (det : ∀ i j, i ≠ j → A i*B j-A j*B i ≠ 0) (l s : ℕ) :
    let P := diagonalParameterForms θ A B
    ∃ T : Submodule k (MvPolynomial (Fin 4) k), Module.Finite k T ∧
      2 * Module.finrank k T ≤ 3*l^2+26*l*s+6*s^2+5*l+2*s+2 ∧
      ∀ a b : Fin 5 → ℕ, (∑ i, a i) = l → (∑ i, b i) = s →
        (∏ i, (P.1 i * ∏ h ∈ Finset.univ.erase i, P.2 h)^a i *
          (P.2 i^2 * ∏ h ∈ Finset.univ.erase i, P.1 h)^b i) ∈ T := by
  classical
  intro P
  let S := diagonalParameterBox k (l+4*s) (4*l+2*s)
  let Q := diagonalJetAlgebra k l s
  obtain ⟨f,own,normal,units⟩ := diagonalJetCharts θ A B hθ det l s
  let F := (LinearMap.pi fun i => (f i).toLinearMap).domRestrict S
  have surj : Function.Surjective F := by
    intro w
    obtain ⟨p,hp,eqn⟩ := diagonalFiveJetInterpolation l s P.1 P.2 S
      (fun a b ha hb => by simpa only [S,P,ha,hb] using parameterMonomialBox θ A B a b) f own normal units w
    exact ⟨⟨p,hp⟩,funext eqn⟩
  have : Module.Finite k (Fin 5 → Q) := Module.Finite.of_surjective F surj
  have : Module.Finite k Q := Module.Finite.of_surjective (LinearMap.proj (R := k) (φ := fun _ : Fin 5 => Q) 0)
    (fun v => ⟨fun _ => v,rfl⟩)
  have rank := F.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj,finrank_top,Module.finrank_pi_fintype] at rank
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at rank
  let T := F.ker.map S.subtype
  let e := Submodule.equivMapOfInjective S.subtype S.subtype_injective F.ker
  refine ⟨T,Module.Finite.equiv e,?_,fun a b ha hb => ?_⟩
  · have bal := diagonalBaseDimensionBalance k l s
    change 2*((l+4*s+1)*(4*l+2*s+1)) = 10*Module.finrank k Q + _ at bal
    have bound := boxRank k (l+4*s) (4*l+2*s)
    change Module.finrank k S ≤ _ at bound
    change 2 * Module.finrank k (F.ker.map S.subtype) ≤ _
    rw [← e.finrank_eq]
    change 5*Module.finrank k Q + Module.finrank k F.ker = Module.finrank k S at rank
    omega
  · refine ⟨⟨_,sectionsInBox θ A B a b l s ha hb⟩,funext fun i => ?_,rfl⟩
    exact diagonalJetProductsVanish l s P.1 P.2 (f i) i (own i).1 (own i).2 a b ha hb

end
end SquareFreeQuintic
