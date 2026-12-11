/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Localization.NumDen
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Squarefree.Basic
public import TauCeti.Algebra.MvPolynomial.Laurent.EulerDerivation
import TauCeti.Algebra.MvPolynomial.Laurent.Polynomial
import TauCeti.Algebra.Polynomial.QuadraticDiscriminant
public import TauCeti.Algebra.MonoidAlgebra.Units
import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

@[expose] public section
namespace SquareFreeQuintic
open TauCeti AddMonoidAlgebra Polynomial
noncomputable section

/-- The four coefficients of the bilinear pencil after clearing y². -/
def bilinearCubic {k : Type*} [CommRing k] (a b c d : k) : k[X] :=
  C a*X^3+C b*X^2+C c*X+C d

/-- A repeated geometric root of a full-width cubic descends to the
coefficient field, where the two displayed identities hold. -/
theorem bilinearCubicRepeatedRoot {k : Type*} [Field k] [CharZero k]
    (a b c d : k) (ha : a ≠ 0) (hd : d ≠ 0) (h : ¬ (bilinearCubic a b c d).Separable) :
    ∃ r : k, r ≠ 0 ∧ (bilinearCubic a b c d).IsRoot r ∧
      b*r^2 = d - 2*a*r^3 ∧ c*r = a*r^3 - 2*d := by
  let F := bilinearCubic a b c d
  have deg : F.natDegree = 3 := by dsimp [F,bilinearCubic]; compute_degree <;> simp [ha]
  have nz : F ≠ 0 := by intro he; simp [he] at deg
  have ns : ¬ Squarefree F := fun hs => h (PerfectField.separable_iff_squarefree.mpr hs)
  rw [squarefree_iff_irreducible_sq_not_dvd_of_ne_zero nz] at ns
  push Not at ns
  obtain ⟨p,hp,⟨g,hg⟩⟩ := ns
  have gn : g ≠ 0 := by rintro rfl; simp [nz] at hg
  have pos : 0 < p.natDegree := hp.natDegree_pos
  rw [hg,natDegree_mul (mul_ne_zero hp.ne_zero hp.ne_zero) gn,natDegree_mul hp.ne_zero hp.ne_zero] at deg
  obtain ⟨r,hr⟩ := exists_root_of_natDegree_eq_one (p := p) (by omega)
  have z : p.eval r = 0 := hr
  have root : F.IsRoot r := by simp [IsRoot,hg,z]
  have deriv : F.derivative.eval r = 0 := by simp [hg,derivative_mul,z]
  have h0 : a*r^3+b*r^2+c*r+d = 0 := by simpa [F,bilinearCubic,IsRoot] using root
  have h1 : 3*a*r^2+2*b*r+c = 0 := by
    norm_num [F,bilinearCubic,derivative_mul,derivative_pow] at deriv
    linear_combination deriv
  exact ⟨r,fun hr => hd (by simpa [hr] using h0),root,
    by linear_combination r*h1-h0,by linear_combination 2*h0-r*h1⟩

/-- In a UFD, squarefree end coefficients force a repeated root of a
full-width cubic to be a unit. Clearing a reduced fraction r = p/q gives
p² dividing the constant term and q² dividing the leading coefficient. -/
theorem bilinearCubicRepeatedUnit {R k : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [Field k] [CharZero k] [Algebra R k] [IsFractionRing R k]
    (a b c d : R) (ha : a ≠ 0) (hd : d ≠ 0) (sa : Squarefree a) (sd : Squarefree d)
    (h : ¬ ((bilinearCubic a b c d).map (algebraMap R k)).Separable) :
    ∃ u : Rˣ, let r := algebraMap R k (u : R)
              ((bilinearCubic a b c d).map (algebraMap R k)).IsRoot r ∧
              b*(u:R)^2 = d-2*a*(u:R)^3 ∧ c*(u:R) = a*(u:R)^3-2*d := by
  let f := algebraMap R k
  have fi : Function.Injective f := IsFractionRing.injective _ _
  have eqn : (bilinearCubic a b c d).map f = bilinearCubic (f a) (f b) (f c) (f d) := by simp [bilinearCubic]
  obtain ⟨r,rn,root,B,Ceq⟩ := bilinearCubicRepeatedRoot (f a) (f b) (f c) (f d)
    ((map_eq_zero_iff f fi).not.mpr ha) ((map_eq_zero_iff f fi).not.mpr hd) (eqn ▸ h)
  let p := IsFractionRing.num R r
  let q : R := IsFractionRing.den R r
  have cop : IsRelPrime p q := IsFractionRing.num_den_reduced R r
  have frac : f p/f q = r := IsFractionRing.mk'_num_den' R r
  have qn : f q ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (IsFractionRing.den R r).property
  have B' := B
  have C' := Ceq
  rw [← frac] at B' C'
  field_simp [qn] at B' C'
  have pd : p^2 ∣ d*q^3 := by
    refine ⟨b*q+2*a*p,fi ?_⟩
    simp only [map_mul,map_pow,map_add,map_ofNat]; linear_combination -B'
  have qd : q^2 ∣ a*p^3 := by
    refine ⟨c*p+2*d*q,fi ?_⟩
    simp only [map_mul,map_pow,map_add,map_ofNat]; linear_combination -C'
  have pu : IsUnit p := sd p (by simpa [pow_two] using (cop.pow (m := 2) (n := 3)).dvd_of_dvd_mul_right pd)
  have qu : IsUnit q := sa q (by simpa [pow_two] using (cop.symm.pow (m := 2) (n := 3)).dvd_of_dvd_mul_right qd)
  let u := pu.unit/qu.unit
  have ur : f (u : R) = r := by
    rw [← frac,eq_div_iff qn,← map_mul]
    congr 1
    change ((pu.unit/qu.unit : Rˣ) : R)*q = p
    calc
      _ = ((pu.unit/qu.unit : Rˣ) : R) * (qu.unit : R) := congrArg _ qu.unit_spec.symm
      _ = p := by rw [← Units.val_mul,div_mul_cancel,pu.unit_spec]
  rw [← ur] at B Ceq
  refine ⟨u,?_,fi ?_,fi ?_⟩
  · change (Polynomial.map f _).IsRoot (f (u : R)); rwa [eqn,ur]
  · simpa only [map_mul,map_pow,map_sub,map_ofNat] using B
  · simpa only [map_mul,map_pow,map_sub,map_ofNat] using Ceq

/-- The three shared homogeneous coordinates restrict to 1, x₁, x₂. -/
def bilinearDirectionExponent : Fin 3 → Fin 2 →₀ ℤ :=
  ![0,Finsupp.single 0 1,Finsupp.single 1 1]

/-- The power n equals −2 in the leading row and 1 in the constant row. -/
def bilinearLaurentRow (n : ℤ) (a : Fin 3 → ℂ) : LaurentRing ℂ (Fin 2) :=
  ∑ i, single (n • bilinearDirectionExponent i) (a i)

private theorem squarefree_of_unit_derivative {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (δ : Derivation R S S) (p : S) (hu : IsUnit (δ p)) : Squarefree p := by
  intro a ha
  obtain ⟨b,hb⟩ := ha
  apply isUnit_of_dvd_unit _ hu
  refine ⟨a*δ b + 2*b*δ a,?_⟩
  rw [hb,δ.leibniz,δ.leibniz]
  simp only [smul_eq_mul]
  ring

private theorem unitMonomial (m : Fin 2 →₀ ℤ) (c : ℂ) (hc : c ≠ 0) :
    IsUnit (single m c : LaurentRing ℂ (Fin 2)) := by
  exact (isUnit_single_iff m c).mpr ⟨⟨toAddUnits m,rfl⟩,hc.isUnit⟩

/-- A nonconstant pure-power endpoint has a unit Euler derivative. This
proves the squarefreeness used on both ends of the cubic, including the
constant-unit case. -/
theorem bilinearLaurentRowSquarefree (n : ℤ) (hn : n ≠ 0) (a : Fin 3 → ℂ)
    (nz : bilinearLaurentRow n a ≠ 0) : Squarefree (bilinearLaurentRow n a) := by
  have deriv (k : Fin 2) : LaurentRing.eulerDerivation k (bilinearLaurentRow n a) =
      single (n • bilinearDirectionExponent k.succ) ((n:ℂ)*a k.succ) := by
    fin_cases k <;> simp [bilinearLaurentRow,bilinearDirectionExponent,Fin.sum_univ_three,
      LaurentRing.eulerDerivation_single]
  by_cases h : ∃ i : Fin 2, a i.succ ≠ 0
  · obtain ⟨i,hi⟩ := h
    exact squarefree_of_unit_derivative (LaurentRing.eulerDerivation i) _ ((deriv i) ▸
      unitMonomial _ _ (mul_ne_zero (Int.cast_ne_zero.mpr hn) hi))
  · push Not at h
    have row : bilinearLaurentRow n a = single 0 (a 0) := by
      rw [bilinearLaurentRow,Fin.sum_univ_succ]
      simp [h,bilinearDirectionExponent]
    rw [row] at nz ⊢
    exact (unitMonomial _ _ (fun he => nz (by simp [he]))).squarefree

/-- A repeated root of a full-width external cubic is a Laurent monomial
over the two independent shared parameters of a threefold section. -/
theorem bilinearCubicLaurentRoot (a d : Fin 3 → ℂ) (b c : LaurentRing ℂ (Fin 2))
    (ha : bilinearLaurentRow (-2) a ≠ 0) (hd : bilinearLaurentRow 1 d ≠ 0)
    (h : ¬ ((bilinearCubic (bilinearLaurentRow (-2) a) b c (bilinearLaurentRow 1 d)).map
      (algebraMap _ (FractionRing (LaurentRing ℂ (Fin 2))))).Separable) :
    ∃ (m : Fin 2 →₀ ℤ) (z : ℂ), z ≠ 0 ∧
      let r : LaurentRing ℂ (Fin 2) := single m z
      b*r^2 = bilinearLaurentRow 1 d - 2*bilinearLaurentRow (-2) a*r^3 ∧
      c*r = bilinearLaurentRow (-2) a*r^3 - 2*bilinearLaurentRow 1 d := by
  let R := LaurentRing ℂ (Fin 2)
  let : UniqueFactorizationMonoid R := UniqueFactorizationMonoid.of_isLocalization
    (Submonoid.closure (Set.range (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) ℂ))) (LaurentRing ℂ (Fin 2))
  let : CharZero R := charZero_of_injective_ringHom (algebraMap ℂ (LaurentRing ℂ (Fin 2))).injective
  let k := FractionRing R
  let : CharZero k := charZero_of_injective_ringHom (IsFractionRing.injective R k)
  obtain ⟨u,_,B,Ceq⟩ := bilinearCubicRepeatedUnit (k := k) _ b c _ ha hd
    (bilinearLaurentRowSquarefree _ (by decide) a ha) (bilinearLaurentRowSquarefree _ (by decide) d hd) h
  obtain ⟨m,z,_,uz,repr⟩ := (AddMonoidAlgebra.isUnit_iff_exists_single (u:R)).mp u.isUnit
  exact ⟨m,z,uz.ne_zero,repr ▸ B,repr ▸ Ceq⟩

private abbrev BExp := Fin 2 →₀ ℤ

/-- The congruence 3m = 2vᵢ + vⱼ forces all three exponent vectors to agree. -/
private theorem cubicExponentMatch (m : BExp) (i j : Fin 3)
    (h : (-2:ℤ) • bilinearDirectionExponent i + (3:ℕ) • m = bilinearDirectionExponent j) :
    i = j ∧ m = bilinearDirectionExponent i := by
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h 1
  fin_cases i <;> fin_cases j <;>
    norm_num [bilinearDirectionExponent,Finsupp.single_apply,Finsupp.smul_apply] at h0 h1 ⊢ <;>
    first | omega | (ext k; fin_cases k <;> norm_num [Finsupp.single_apply] <;> omega)

private theorem cubicExponentInjective (n : ℤ) (hn : n ≠ 0) :
    Function.Injective (fun i => n • bilinearDirectionExponent i) := by
  intro i j e
  have h0 := DFunLike.congr_fun e 0
  have h1 := DFunLike.congr_fun e 1
  fin_cases i <;> fin_cases j <;> norm_num [bilinearDirectionExponent,Finsupp.single_apply,
    Finsupp.smul_apply] at h0 h1 ⊢ <;> omega

/-- Coefficient comparison in C r = A r³ − 2 D. Each nonzero endpoint
coefficient must have the exponent of the same shared coordinate. -/
theorem bilinearCubicEndpointSupport (a d : Fin 3 → ℂ) (c z : ℂ) (m : Fin 2 →₀ ℤ) (hz : z ≠ 0)
    (eqn : single 0 c * single m z =
      bilinearLaurentRow (-2) a*(single m z)^3 - 2*bilinearLaurentRow 1 d) :
    ∀ i, m ≠ bilinearDirectionExponent i → a i = 0 ∧ d i = 0 := by
  classical
  let v := bilinearDirectionExponent
  let u (i : Fin 3) := (-2:ℤ) • v i + (3:ℕ) • m
  have vi : Function.Injective v := by simpa using cubicExponentInjective 1 one_ne_zero
  have ui : Function.Injective u := fun i j h => cubicExponentInjective (-2) (by decide) (add_right_cancel h)
  have vs (e : BExp) : (bilinearLaurentRow 1 d).coeff e = ∑ i, if v i = e then d i else 0 := by
    simp [bilinearLaurentRow,v,AddMonoidAlgebra.coeff_sum,Finsupp.coe_finsetSum,coeff_single,Finsupp.single_apply]
  have us (e : BExp) : (bilinearLaurentRow (-2) a*(single m z)^3).coeff e =
      ∑ i, if u i = e then a i*z^3 else 0 := by
    simp only [bilinearLaurentRow,single_pow,Finset.sum_mul,single_mul_single,AddMonoidAlgebra.coeff_sum,
      Finsupp.coe_finsetSum,Finset.sum_apply,coeff_single,Finsupp.single_apply,u,v]
  have cf (e : BExp) := congrArg (fun p : LaurentRing ℂ (Fin 2) => p.coeff e) eqn
  simp only [single_mul_single,zero_add,AddMonoidAlgebra.coeff_sub,two_mul,AddMonoidAlgebra.coeff_add,Finsupp.sub_apply,
    Finsupp.add_apply,coeff_single,Finsupp.single_apply,vs,us] at cf
  have onlyTerm (f : Fin 3 → BExp) (inj : Function.Injective f) (w : Fin 3 → ℂ) (i : Fin 3) :
      (∑ j, if f j = f i then w j else 0) = w i := by
    simp [inj.eq_iff]
  intro i ne
  have um : m ≠ u i := by
    intro he
    apply ne
    ext j
    have e := DFunLike.congr_fun he j
    simp [u] at e
    change m j = v i j
    omega
  have uv (j) : u i ≠ v j := fun h => ne (cubicExponentMatch _ _ _ h).2
  have vu (j) : u j ≠ v i := by
    intro h
    obtain ⟨rfl,hm⟩ := cubicExponentMatch _ _ _ h
    exact ne hm
  have ai := cf (u i)
  have di := cf (v i)
  rw [onlyTerm u ui] at ai
  rw [onlyTerm v vi] at di
  simp [um,fun j => Ne.symm (uv j)] at ai
  change m ≠ v i at ne
  simp [vu,ne] at di
  exact ⟨ai.resolve_right hz,by linear_combination di / 2⟩

/-- Coefficients of the y² row indexed by bᵢ aₕ for shared i,h. -/
def bilinearMiddleRow (b : Fin 3 × Fin 3 → ℂ) : LaurentRing ℂ (Fin 2) :=
  ∑ p, single (bilinearDirectionExponent p.2 - 2 • bilinearDirectionExponent p.1) (b p)

private theorem bilinearPairInjective : Function.Injective (fun p : Fin 3 × Fin 3 =>
    bilinearDirectionExponent p.2 - 2 • bilinearDirectionExponent p.1) := by
  let coord (i : Fin 3) : Fin 2 → ℤ := ![![0,0],![1,0],![0,1]] i
  have table : Function.Injective (fun p : Fin 3 × Fin 3 => fun k =>
      coord p.2 k - 2*coord p.1 k) := by decide
  have val (i k) : bilinearDirectionExponent i k = coord i k := by
    fin_cases i <;> fin_cases k <;> simp [bilinearDirectionExponent,coord]
  intro p r h
  apply table
  funext k
  simpa [Finsupp.smul_apply,val,two_mul] using DFunLike.congr_fun h k

/-- For width three, a nonseparable external cubic can only use
one shared index, in addition to the complementary index. -/
theorem bilinearCubicOnlyPair (a d : Fin 3 → ℂ) (b : Fin 3 × Fin 3 → ℂ) (c : ℂ)
    (ha : bilinearLaurentRow (-2) a ≠ 0) (hd : bilinearLaurentRow 1 d ≠ 0)
    (h : ¬ ((bilinearCubic (bilinearLaurentRow (-2) a) (bilinearMiddleRow b) (single 0 c)
      (bilinearLaurentRow 1 d)).map (algebraMap _ (FractionRing (LaurentRing ℂ (Fin 2))))).Separable) :
    ∃ k : Fin 3, (∀ i ≠ k, a i = 0 ∧ d i = 0) ∧ ∀ p ≠ (k,k), b p = 0 := by
  classical
  obtain ⟨m,z,hz,B,Ceq⟩ := bilinearCubicLaurentRoot a d (bilinearMiddleRow b) (single 0 c) ha hd h
  have support := bilinearCubicEndpointSupport a d c z m hz Ceq
  obtain ⟨k,hk⟩ : ∃ k, m = bilinearDirectionExponent k := by
    by_contra! empty
    apply hd
    simp [bilinearLaurentRow,fun i => (support i (empty i)).2]
  subst m
  let v := bilinearDirectionExponent
  have vi : Function.Injective v := by simpa using cubicExponentInjective 1 one_ne_zero
  have sparse (i : Fin 3) (ne : i ≠ k) : a i = 0 ∧ d i = 0 :=
    support i (fun eq => ne (vi eq).symm)
  refine ⟨k,sparse,fun p ne => ?_⟩
  have row (n : ℤ) (f : Fin 3 → ℂ) (h : ∀ i ≠ k, f i = 0) :
      bilinearLaurentRow n f = single (n • v k) (f k) :=
    Finset.sum_eq_single k (fun i _ ni => by simp [h i ni]) (by simp)
  rw [row (-2) a (fun i hi => (sparse i hi).1),row 1 d (fun i hi => (sparse i hi).2)] at B
  let e (p : Fin 3 × Fin 3) := v p.2 - 2 • v p.1 + 2 • v k
  have ei : Function.Injective e := fun i j h => bilinearPairInjective (add_right_cancel h)
  have ek : e (k,k) = v k := by dsimp [e]; abel
  have outside : v k ≠ e p := fun h => ne (ei (h.symm.trans ek.symm))
  have scr : (-2:ℤ) • v k + (3:ℕ) • v k = v k := by abel
  have lhs : (bilinearMiddleRow b * single (v k) z ^ 2).coeff (e p) = b p*z^2 := by
    simp only [bilinearMiddleRow,single_pow,Finset.sum_mul,single_mul_single,AddMonoidAlgebra.coeff_sum,
      Finsupp.coe_finsetSum,Finset.sum_apply,coeff_single,Finsupp.single_apply]
    change (∑ j, if e j = e p then b j*z^2 else 0) = _
    simp [ei.eq_iff]
  have rhs := congrArg (fun f : LaurentRing ℂ (Fin 2) => f.coeff (e p)) B
  change (bilinearMiddleRow b * single (v k) z ^ 2).coeff (e p) = _ at rhs
  change (bilinearMiddleRow b * single (v k) z ^ 2).coeff (e p) =
    (single ((1:ℤ) • v k) (d k) - 2*single ((-2:ℤ) • v k) (a k)*(single (v k) z)^3).coeff (e p) at rhs
  rw [lhs] at rhs
  simp only [one_smul,two_mul,add_mul,single_pow,single_mul_single,scr,AddMonoidAlgebra.coeff_sub,
    AddMonoidAlgebra.coeff_add,Finsupp.sub_apply,Finsupp.add_apply,coeff_single,Finsupp.single_apply,
    ite_eq_right outside,zero_add,sub_zero] at rhs
  exact (mul_eq_zero.mp rhs).resolve_right (pow_ne_zero _ hz)

private abbrev BilinearRing := LaurentRing ℂ (Fin 2)

private theorem rowCoefficient {ι : Type*} [Fintype ι] (e : ι → BExp) (inj : Function.Injective e)
    (w : ι → ℂ) (i : ι) :
    (∑ j, single (e j) (w j) : BilinearRing).coeff (e i) = w i := by
  classical
  simp [AddMonoidAlgebra.coeff_sum,Finsupp.coe_finsetSum,coeff_single,Finsupp.single_apply,inj.eq_iff]

private theorem unitRowSupport {ι : Type*} [Fintype ι] (e : ι → BExp) (inj : Function.Injective e)
    (w : ι → ℂ) (unit : IsUnit (∑ i, single (e i) (w i) : BilinearRing)) :
    ∃ k, w k ≠ 0 ∧ (∀ i ≠ k, w i = 0) ∧
      (∑ i, single (e i) (w i) : BilinearRing) = single (e k) (w k) := by
  classical
  obtain ⟨m,z,_,uz,repr⟩ := (AddMonoidAlgebra.isUnit_iff_exists_single _).mp unit
  have coefficient (i : ι) := congrArg (fun f : BilinearRing => f.coeff (e i)) repr
  simp only [rowCoefficient e inj,coeff_single,Finsupp.single_apply] at coefficient
  obtain ⟨k,hk⟩ : ∃ k, w k ≠ 0 := by
    by_contra! empty
    exact unit.ne_zero (by simp [empty])
  have ek : m = e k := by by_contra ne; exact hk (by simpa [ne] using coefficient k)
  have sparse (i : ι) (hi : i ≠ k) : w i = 0 := by
    simpa [ek,inj.eq_iff,Ne.symm hi] using coefficient i
  exact ⟨k,hk,sparse,Finset.sum_eq_single k (fun i _ hi => by simp [sparse i hi]) (by simp)⟩

/-- A nonseparable quadratic over the fraction field has zero discriminant
already in the Laurent coefficient ring. -/
private theorem bilinearDiscriminant (a b c : BilinearRing) (ha : a ≠ 0)
    (h : ¬ ((C a * X^2 + C b * X + C c).map (algebraMap BilinearRing (FractionRing BilinearRing))).Separable) :
    b^2 = 4*a*c := by
  let f := algebraMap BilinearRing (FractionRing BilinearRing)
  have fi : Function.Injective f := IsFractionRing.injective _ _
  have fa : f a ≠ 0 := (map_eq_zero_iff f fi).not.mpr ha
  have disc : discrim (f a) (f b) (f c) = 0 := by
    by_contra ne
    exact h (by simpa [f] using (Polynomial.separable_quadratic_iff_discrim_ne_zero fa).mpr ne)
  apply fi
  simpa only [map_pow,map_mul,map_ofNat] using sub_eq_zero.mp disc

private theorem bilinearExponentDiagonal (p : Fin 3 × Fin 3) (k : Fin 3)
    (e : bilinearDirectionExponent p.2 - 2 • bilinearDirectionExponent p.1 = -bilinearDirectionExponent k) :
    p = (k,k) := by
  apply bilinearPairInjective
  change _ = bilinearDirectionExponent k - 2 • bilinearDirectionExponent k
  exact e.trans (by abel)

/-- In the width-two case with nonzero constant row, C² = 4 B D forces
both factors to be Laurent units. Their opposite exponents select the
same shared index. -/
theorem bilinearLowerQuadraticOnlyPair (b : Fin 3 × Fin 3 → ℂ) (c : ℂ) (d : Fin 3 → ℂ)
    (hb : bilinearMiddleRow b ≠ 0) (hd : bilinearLaurentRow 1 d ≠ 0)
    (h : ¬ ((C (bilinearMiddleRow b)*X^2 + C (single 0 c)*X + C (bilinearLaurentRow 1 d)).map
      (algebraMap _ (FractionRing (LaurentRing ℂ (Fin 2))))).Separable) :
    ∃ k, (∀ i ≠ k, d i = 0) ∧ ∀ p ≠ (k,k), b p = 0 := by
  let B := bilinearMiddleRow b
  let D := bilinearLaurentRow 1 d
  let v := bilinearDirectionExponent
  have four : IsUnit (4 : BilinearRing) := unitMonomial 0 4 (by norm_num)
  have eqn := bilinearDiscriminant B (single 0 c) D hb h
  have cn : c ≠ 0 := by
    rintro rfl
    exact (mul_ne_zero (mul_ne_zero four.ne_zero hb) hd) (by simpa using eqn.symm)
  have both : IsUnit (4*B*D) := eqn ▸ (unitMonomial 0 c cn).pow 2
  obtain ⟨p,bp,bs,br⟩ := unitRowSupport _ bilinearPairInjective b
    (isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left both))
  obtain ⟨k,dk,ds,dr⟩ := unitRowSupport _ (cubicExponentInjective 1 one_ne_zero) d
    (isUnit_of_mul_isUnit_right both)
  change (single 0 c : BilinearRing)^2 = 4*(∑ j, single (v j.2 - 2 • v j.1) (b j))*
    (∑ i, single ((1:ℤ) • v i) (d i)) at eqn
  rw [br,dr] at eqn
  simp only [single_pow,smul_zero,one_smul,AddMonoidAlgebra.ofNat_def,single_mul_single,zero_add] at eqn
  have ex := ((AddMonoidAlgebra.single_inj.mp eqn).resolve_right (fun e => (pow_ne_zero 2 cn) e.1)).1
  have same := bilinearExponentDiagonal p k (eq_neg_of_add_eq_zero_left ex.symm)
  exact ⟨k,ds,same ▸ bs⟩

/-- When the constant row vanishes, divide by y before testing the
quadratic A y² + B y + C. Its squarefree leading row and the unit C
force both A and B to be monomials. -/
theorem bilinearUpperQuadraticOnlyPair (a : Fin 3 → ℂ) (b : Fin 3 × Fin 3 → ℂ) (c : ℂ)
    (ha : bilinearLaurentRow (-2) a ≠ 0) (hc : c ≠ 0)
    (h : ¬ ((C (bilinearLaurentRow (-2) a)*X^2 + C (bilinearMiddleRow b)*X + C (single 0 c)).map
      (algebraMap _ (FractionRing (LaurentRing ℂ (Fin 2))))).Separable) :
    ∃ k, (∀ i ≠ k, a i = 0) ∧ ∀ p ≠ (k,k), b p = 0 := by
  let A := bilinearLaurentRow (-2) a
  let B := bilinearMiddleRow b
  let v := bilinearDirectionExponent
  have eqn := bilinearDiscriminant A B (single 0 c) ha h
  have scale : IsUnit ((4 : BilinearRing)*single 0 c) :=
    (unitMonomial 0 4 (by norm_num)).mul (unitMonomial 0 c hc)
  have eq' : B^2 = A*(4*single 0 c) := by rw [eqn]; ring
  have divides : B^2 ∣ A := scale.dvd_mul_right.mp (dvd_of_eq eq')
  have bu : IsUnit B := bilinearLaurentRowSquarefree (-2) (by decide) a ha B (by simpa [pow_two] using divides)
  have au : IsUnit A := isUnit_of_dvd_unit (eq' ▸ dvd_mul_right ..) (bu.pow 2)
  obtain ⟨k,ak,as',ar⟩ := unitRowSupport _ (cubicExponentInjective (-2) (by decide)) a au
  obtain ⟨p,bp,bs,br⟩ := unitRowSupport _ bilinearPairInjective b bu
  change (∑ j, single (v j.2 - 2 • v j.1) (b j) : BilinearRing)^2 =
    4*(∑ i, single ((-2:ℤ) • v i) (a i))*single 0 c at eqn
  rw [ar,br] at eqn
  simp only [single_pow,AddMonoidAlgebra.ofNat_def,single_mul_single,zero_add,add_zero] at eqn
  have ex := ((AddMonoidAlgebra.single_inj.mp eqn).resolve_right (fun e => (pow_ne_zero 2 bp) e.1)).1
  have same : p = (k,k) := by
    apply bilinearExponentDiagonal
    ext j
    have ej := DFunLike.congr_fun ex j
    simp only [Finsupp.smul_apply,Finsupp.sub_apply,Finsupp.neg_apply,nsmul_eq_mul,zsmul_eq_mul] at ej ⊢
    norm_num at ej ⊢
    omega
  exact ⟨k,as',same ▸ bs⟩

/-- Distinct exponents keep every nonzero specialized endpoint coefficient
visible. The shared directions are independent Laurent variables. -/
theorem bilinearLaurentRowZero (n : ℤ) (hn : n ≠ 0) (a : Fin 3 → ℂ) :
    bilinearLaurentRow n a = 0 ↔ ∀ i, a i = 0 := by
  constructor
  · intro eqn i
    rw [← rowCoefficient _ (cubicExponentInjective n hn) a i]
    change (bilinearLaurentRow n a).coeff _ = 0
    simp [eqn]
  · intro h
    simp [bilinearLaurentRow,h]

theorem bilinearMiddleRowZero (b : Fin 3 × Fin 3 → ℂ) :
    bilinearMiddleRow b = 0 ↔ ∀ p, b p = 0 := by
  constructor
  · intro eqn p
    rw [← rowCoefficient _ bilinearPairInjective b p]
    change (bilinearMiddleRow b).coeff _ = 0
    simp [eqn]
  · intro h
    simp [bilinearMiddleRow,h]

/-- The power of the added coordinate removed on the torus chart. -/
def bilinearCoordinatePower {R : Type*} [Zero R] (b c d : R) : ℕ := by
  classical exact if d ≠ 0 then 0 else if c ≠ 0 then 1 else if b ≠ 0 then 2 else 3

/-- The specialized pencil after removing all structural factors y. -/
def bilinearReducedPencil {R : Type*} [CommRing R] (a b c d : R) : R[X] := by
  classical exact if d ≠ 0 then bilinearCubic a b c d else if c ≠ 0 then C a*X^2+C b*X+C c
    else if b ≠ 0 then C a*X+C b else C a

theorem bilinearReducedFactorization {R : Type*} [CommRing R] (a b c d : R) :
    bilinearCubic a b c d = X^(bilinearCoordinatePower b c d)*bilinearReducedPencil a b c d := by
  classical
  by_cases hd : d = 0 <;> by_cases hc : c = 0 <;> by_cases hb : b = 0 <;>
    simp [bilinearReducedPencil,bilinearCoordinatePower,hd,hc,hb,bilinearCubic] <;> ring

private theorem linearSeparable {k : Type*} [Field k] (a b : k) (hb : b ≠ 0) :
    (C a*X + C b).Separable := by
  by_cases ha : a = 0
  · simpa [ha] using (separable_C b).mpr hb.isUnit
  · rw [separable_def]
    refine ⟨0,C a⁻¹,?_⟩
    simp [derivative_mul,← C_mul,ha]

/-- In a threefold chart with support beyond two indices, every external
fibre with nonzero row weights has a separable reduced pencil. The input
arrays already contain those weights. Widths zero and one are included. -/
theorem bilinearReducedSeparable (a d : Fin 3 → ℂ) (b : Fin 3 × Fin 3 → ℂ) (c : ℂ)
    (many : ¬ ∃ k, (∀ i ≠ k, a i = 0 ∧ d i = 0) ∧ ∀ p ≠ (k,k), b p = 0) :
    ((bilinearReducedPencil (bilinearLaurentRow (-2) a) (bilinearMiddleRow b) (single 0 c)
      (bilinearLaurentRow 1 d)).map (algebraMap _ (FractionRing (LaurentRing ℂ (Fin 2))))).Separable := by
  let A := bilinearLaurentRow (-2) a
  let B := bilinearMiddleRow b
  let G : BilinearRing := single 0 c
  let D := bilinearLaurentRow 1 d
  let f := algebraMap BilinearRing (FractionRing BilinearRing)
  have nz (x : BilinearRing) := (map_eq_zero_iff f (IsFractionRing.injective _ _) (x := x)).not
  change ((bilinearReducedPencil A B G D).map f).Separable
  by_cases hd : D ≠ 0
  · rw [bilinearReducedPencil,ite_eq_left hd]
    by_cases ha : A ≠ 0
    · by_contra bad
      exact many (bilinearCubicOnlyPair a d b c ha hd bad)
    · have az := (bilinearLaurentRowZero (-2) (by decide) a).mp (not_ne_iff.mp ha)
      rw [bilinearCubic,not_ne_iff.mp ha,C_0,zero_mul,zero_add]
      by_cases hb : B ≠ 0
      · by_contra bad
        obtain ⟨k,ds,bs⟩ := bilinearLowerQuadraticOnlyPair b c d hb hd bad
        exact many ⟨k,fun i hi => ⟨az i,ds i hi⟩,bs⟩
      · simpa [not_ne_iff.mp hb] using linearSeparable (f G) (f D) ((nz _).mpr hd)
  · have dz := (bilinearLaurentRowZero 1 one_ne_zero d).mp (not_ne_iff.mp hd)
    rw [bilinearReducedPencil,ite_eq_right hd]
    by_cases hg : G ≠ 0
    · rw [ite_eq_left hg]
      by_cases ha : A ≠ 0
      · by_contra bad
        have hc : c ≠ 0 := fun h => hg (by simp [G,h])
        obtain ⟨k,as',bs⟩ := bilinearUpperQuadraticOnlyPair a b c ha hc bad
        exact many ⟨k,fun i hi => ⟨as' i hi,dz i⟩,bs⟩
      · simpa [not_ne_iff.mp ha] using linearSeparable (f B) (f G) ((nz _).mpr hg)
    · rw [ite_eq_right hg]
      by_cases hb : B ≠ 0
      · simpa [hb] using linearSeparable (f A) (f B) ((nz _).mpr hb)
      · have bz := (bilinearMiddleRowZero b).mp (not_ne_iff.mp hb)
        have ha : A ≠ 0 := by
          intro zero
          have az := (bilinearLaurentRowZero (-2) (by decide) a).mp zero
          exact many ⟨0,fun i _ => ⟨az i,dz i⟩,fun p _ => bz p⟩
        simpa [hb] using (separable_C (f A)).mpr (isUnit_iff_ne_zero.mpr ((nz _).mpr ha))

end
end SquareFreeQuintic
