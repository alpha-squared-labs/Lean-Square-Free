/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Tactic

/-! The ten coordinate lines, and the numerical boundary deductions.
The geometric intersection multiplicities are explicit inputs. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset
open Fin.NatCast

/-- The Bézout slice. If no component of the coordinate hyperplane
section is supported at a coordinate vertex, one quadric through all
five vertices simultaneously avoids every given component prime. -/
theorem fibreBoundaryVertexQuadric {k J : Type*} [Field k] [Infinite k] [Finite J]
    (P : J → Ideal (MvPolynomial (Fin 5) k)) (prime : ∀ j, (P j).IsPrime)
    (offVertex : ∀ j (v : Fin 5), ∃ i ≠ v, MvPolynomial.X i ∉ P j) :
    ∃ Q : MvPolynomial (Fin 5) k, Q ≠ 0 ∧ Q.IsHomogeneous 2 ∧
      (∀ v : Fin 5, MvPolynomial.eval (Pi.single v (1:k)) Q = 0) ∧ ∀ j, Q ∉ P j := by
  classical
  let cross : Set (MvPolynomial (Fin 5) k) :=
    {p | ∃ i h : Fin 5, i ≠ h ∧ p = MvPolynomial.X i * MvPolynomial.X h}
  let S := Submodule.span k cross
  let bad : Option J → Submodule k S
    | none => ⊥
    | some j => ((P j).restrictScalars k).comap S.subtype
  have proper (j : Option J) : bad j ≠ ⊤ := by
    cases j with
    | none =>
      let p : MvPolynomial (Fin 5) k := MvPolynomial.X 0 * MvPolynomial.X 1
      have ps : p ∈ S := Submodule.subset_span (show p ∈ cross from ⟨0,1,by decide,rfl⟩)
      intro all
      have zero : (⟨p,ps⟩ : S) ∈ bad none := all ▸ Submodule.mem_top
      exact (mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _))
        (congrArg Subtype.val (show (⟨p,ps⟩ : S) = 0 from zero) : p = 0)
    | some j =>
      obtain ⟨i,_,hi⟩ := offVertex j 0
      obtain ⟨h,ne,hh⟩ := offVertex j i
      let p : MvPolynomial (Fin 5) k := MvPolynomial.X i * MvPolynomial.X h
      have ps : p ∈ S := Submodule.subset_span (show p ∈ cross from ⟨i,h,ne.symm,rfl⟩)
      intro all
      have mem : (⟨p,ps⟩ : S) ∈ bad (some j) := all ▸ Submodule.mem_top
      exact (prime j).mul_notMem hi hh mem
  obtain ⟨Q,avoid⟩ := Submodule.exists_forall_notMem_of_forall_ne_top bad proper
  have degree : S ≤ MvPolynomial.homogeneousSubmodule (Fin 5) k 2 := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,h,_,rfl⟩
    exact (MvPolynomial.isHomogeneous_X k i).mul (MvPolynomial.isHomogeneous_X k h)
  refine ⟨Q,fun h => avoid none (show Q = 0 from Subtype.ext h),degree Q.property,?_,fun j => avoid (some j)⟩
  intro v
  let f := MvPolynomial.aeval (R := k) (Pi.single v (1:k))
  have vanish : S ≤ f.toLinearMap.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,h,ne,rfl⟩
    change f (MvPolynomial.X i * MvPolynomial.X h) = 0
    by_cases vi : i = v
    · subst i
      simp [f,Pi.single_eq_of_ne ne.symm]
    · simp [f,Pi.single_eq_of_ne vi]
  simpa only [LinearMap.mem_ker,AlgHom.toLinearMap_apply,f,MvPolynomial.aeval_eq_eval] using vanish Q.property

/-- In cyclic coordinates the ten unordered pairs have the unique form
{i,i+1} or {i,i+2}. Three lines in each orbit lie in a fixed coordinate
hyperplane. -/
theorem fibreBoundaryLineOrbits :
    (∀ a b : Fin 5, a ≠ b → ∃! p : Fin 5 × Fin 2,
      ({a,b} : Finset (Fin 5)) = {p.1,p.1+((p.2.val+1 : ℕ) : Fin 5)}) ∧
    ∀ a : Fin 5, ∀ j : Fin 2,
      (univ.filter (fun i : Fin 5 => i ≠ a ∧ i+((j.val+1 : ℕ) : Fin 5) ≠ a)).card = 3 := by
  unfold ExistsUnique
  decide

/-- The two line weights determine both the hyperplane sum and the sum
over all ten lines. In particular the latter is a multiple of five. -/
theorem fibreBoundaryOrbitSums (m : Fin 5 → Fin 2 → ℕ)
    (cyclic : ∀ i j, m (i+1) j = m i j) :
    let k := m 0 0 + m 0 1
    (∑ j : Fin 2, ∑ i : Fin 5, m i j) = 5*k ∧
      ∀ a : Fin 5, (∑ j : Fin 2, ∑ i ∈ univ.filter
        (fun i : Fin 5 => i ≠ a ∧ i+((j.val+1 : ℕ) : Fin 5) ≠ a), m i j) = 3*k := by
  intro k
  have same (j : Fin 2) (i : Fin 5) : m i j = m 0 j := by
    have h1 := cyclic 0 j
    have h2 := cyclic 1 j
    have h3 := cyclic 2 j
    have h4 := cyclic 3 j
    change m 1 j = m 0 j at h1
    change m 2 j = m 1 j at h2
    change m 3 j = m 2 j at h3
    change m 4 j = m 3 j at h4
    fin_cases i <;> first | rfl | exact h1 | exact h2.trans h1 | exact h3.trans (h2.trans h1) | exact h4.trans (h3.trans (h2.trans h1))
  constructor
  · simp_rw [same]
    simp [k,Fin.sum_univ_two,Nat.mul_add]
  · intro a
    simp_rw [same]
    simp only [sum_const,fibreBoundaryLineOrbits.2,smul_eq_mul,Fin.sum_univ_two,k,Nat.mul_add]

/-- The orbit refinement of Bézout's bounds, including the integer part
for small base degree. The two inputs are the vertex slice by a
quadric and the coordinate hyperplane slice on the base surface. -/
theorem fibreBoundaryMultiplicityBounds (e v : ℕ) (m : Fin 5 → Fin 2 → ℕ)
    (cyclic : ∀ i j, m (i+1) j = m i j) (vertex : 4*v ≤ 2*e)
    (plane : ∀ a : Fin 5, ∑ j : Fin 2, ∑ i ∈ univ.filter
      (fun i : Fin 5 => i ≠ a ∧ i+((j.val+1 : ℕ) : Fin 5) ≠ a), m i j ≤ e) :
    let lines := ∑ j : Fin 2, ∑ i : Fin 5, m i j
    v ≤ e/2 ∧ 3*lines ≤ 5*e ∧ lines ≤ 5*(e/3) := by
  intro lines
  obtain ⟨total,slice⟩ := fibreBoundaryOrbitSums m cyclic
  have bound := (slice 0).symm.le.trans (plane 0)
  change lines = _ at total
  omega

/-- The two boundary subtractions. Once their
geometric multiplicities are supplied, the same
two incidence bounds give for every positive t. -/
theorem fibreVolumeOfBoundary (e v lines : ℕ) (t V : ℝ) (ht : 0 ≤ t)
    (vertex : v ≤ e/2) (line : 3*lines ≤ 5*e) :
    (((e:ℝ)*(12*t^3+18*t^2+3*t) - 20*v*t^3 - 6*t^2*lines ≤ V) →
      e*(2*t^3+8*t^2+3*t) ≤ V) ∧
    (((e:ℝ)*(6+36*t+24*t^2) - 10*v - 12*t*lines ≤ V) →
      e*(1+16*t+24*t^2) ≤ V) := by
  have hv : 2*(v:ℝ) ≤ e := by exact_mod_cast (by omega : 2*v ≤ e)
  have hm : 3*(lines:ℝ) ≤ 5*e := by exact_mod_cast line
  constructor
  · intro vol
    nlinarith only [vol,mul_le_mul_of_nonneg_right hv (pow_nonneg ht 3),
      mul_le_mul_of_nonneg_right hm (sq_nonneg t)]
  · intro vol
    nlinarith only [vol,hv,mul_le_mul_of_nonneg_right hm ht]

private theorem cubeRootLower {x y : ℝ} (hx : 0 ≤ x) (hc : x^3 ≤ y) : x ≤ y^(1/3:ℝ) := by
  have eqn : (x^3)^(1/3:ℝ) = x := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hx]
    norm_num
  exact eqn ▸ Real.rpow_le_rpow (pow_nonneg hx _) hc (by norm_num : (0:ℝ) ≤ 1/3)

/-- A rational certificate after factoring out the common scale of a table row.
Here b is twice the lower volume and q/10000 bounds the normalized saving. -/
private theorem halfFibreCertificate (B m scale : ℝ) (b n q : ℕ)
    (hs : 1 ≤ scale) (hm : 0 < m) (vol : scale*b ≤ 2*B) (mult : m ≤ scale*n)
    (saveCube : q^3*n ≤ 100*15605^2)
    (costCube : 16*10000^3 < 27*(652+q)^3*b) :
    (2/3:ℝ)/B^(1/3:ℝ) - (0.15605^2/m)^(1/3:ℝ) < 0.0652 := by
  let u : ℝ := q/10000
  let z := scale^(1/3:ℝ)
  let y := B^(1/3:ℝ)
  let x := (0.15605^2/m)^(1/3:ℝ)
  have sp : 0 < scale := lt_of_lt_of_le zero_lt_one hs
  have bn : 0 < b := Nat.pos_of_ne_zero fun h => by simp [h] at costCube
  have bp : 0 < B := by linarith only [vol,mul_pos sp (Nat.cast_pos.mpr bn : 0 < (b:ℝ))]
  have rootCube (a : ℝ) (ha : 0 ≤ a) : (a^(1/3:ℝ))^3 = a := by
    rw [← Real.rpow_natCast,← Real.rpow_mul ha]
    norm_num
  have z3 := rootCube scale sp.le
  have y3 := rootCube B bp.le
  have x3 := rootCube (0.15605^2/m) (by positivity)
  change z^3 = scale at z3
  change y^3 = B at y3
  change x^3 = 0.15605^2/m at x3
  have z1 : 1 ≤ z := Real.one_le_rpow hs (by norm_num)
  have yp : 0 < y := Real.rpow_pos_of_pos bp _
  have un : 0 ≤ u := by dsimp [u]; positivity
  have sn : u^3*(n:ℝ) ≤ 0.15605^2 := by
    dsimp [u]
    have c : (q:ℝ)^3*n ≤ 100*15605^2 := by exact_mod_cast saveCube
    linarith only [c]
  have cost : (2/3:ℝ)^3 < (0.0652+u)^3*(b/2) := by
    dsimp [u]
    have c : (16:ℝ)*10000^3 < 27*(652+(q:ℝ))^3*b := by exact_mod_cast costCube
    linarith only [c]
  have saving : u ≤ z*x := by
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity : 0 ≤ z*x)
    rw [mul_pow,z3,x3,mul_div_assoc']
    apply (le_div_iff₀ hm).mpr
    calc
      u^3*m ≤ u^3*(scale*n) := by gcongr
      _ = scale*(u^3*n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left sn sp.le
  have upper : (2/3:ℝ)*z < (0.0652+u)*y := by
    apply lt_of_pow_lt_pow_left₀ 3 (by positivity)
    rw [mul_pow,mul_pow,z3,y3]
    calc
      _ < ((0.0652+u)^3*(b/2))*scale := mul_lt_mul_of_pos_right cost sp
      _ = (0.0652+u)^3*(scale*b/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [vol]) (by positivity)
  have strict : z*((2/3)/y-x) < 0.0652 := by
    have h := (div_lt_iff₀ yp).mpr upper
    rw [mul_comm (2/3) z,mul_div_assoc] at h
    linarith only [h,saving]
  by_contra! h
  change 0.0652 ≤ (2/3)/y-x at h
  exact strict.not_ge ((le_mul_of_one_le_left (by norm_num : (0:ℝ) ≤ 0.0652) z1).trans
    (mul_le_mul_of_nonneg_left h (by positivity)))

/-- Integer comparisons for all ordinary rows of the prime-factor table.
The last index counts whole five-cycle orbits with multiplicities. -/
private theorem halfFibreSmallRows :
    ∀ e : Fin 10, ∀ k : Fin 4, 0 < e.val → 3*k.val ≤ e.val →
      ¬ (e.val = 6 ∧ k.val = 2) →
      let b := 15*e.val - 5*(e.val/2) - 15*k.val
      let n := if e.val < 5*k.val then e.val-1 else e.val
      let q := ([0,2898,2300,2009,1825,1695,1595,1515,1449,1393] : List ℕ)[n]?.getD 0
      q^3*n ≤ 100*15605^2 ∧ 16*10000^3 < 27*(652+q)^3*b := by
  decide

/-- Outside the exceptional degree-six row. The hypotheses are the
half-height boundary subtraction, the incidences and the two central
multiplicity bounds. Degrees at least ten share one certificate. -/
theorem ordinaryDirectionFibreThreshold (e k : ℕ) (B m : ℝ) (he : 0 < e)
    (orbits : 3*k ≤ e) (hm : 0 < m) (hmdeg : m ≤ e)
    (sharp : e < 5*k → m ≤ (e:ℝ)-1)
    (volume : 15*(e:ℝ) - 5*(e/2:ℕ) - 15*k ≤ 2*B)
    (ordinary : ¬ (e = 6 ∧ k = 2)) :
    (2/3:ℝ)/B^(1/3:ℝ) - (0.15605^2/m)^(1/3:ℝ) < 0.0652 := by
  by_cases small : e < 10
  · let b := 15*e - 5*(e/2) - 15*k
    let n := if e < 5*k then e-1 else e
    have rows := halfFibreSmallRows ⟨e,small⟩ ⟨k,by omega⟩ he orbits ordinary
    apply halfFibreCertificate B m 1 b n _ (by norm_num) hm _ _ rows.1 rows.2
    · have h : b+5*(e/2)+15*k = 15*e := by dsimp [b]; omega
      have hr : (b:ℝ)+5*(e/2:ℕ)+15*k = 15*e := by exact_mod_cast h
      linarith only [hr,volume]
    · dsimp [n]
      split_ifs with h
      · rw [Nat.cast_sub (by omega : 1 ≤ e)]
        simpa using sharp h
      · simpa using hmdeg
  · have big : (10:ℝ) ≤ e := by exact_mod_cast (by omega : 10 ≤ e)
    have vk : (3:ℝ)*k ≤ e := by exact_mod_cast orbits
    have vv : (2:ℝ)*(e/2:ℕ) ≤ e := by exact_mod_cast (by omega : 2*(e/2) ≤ e)
    apply halfFibreCertificate B m ((e:ℝ)/10) 75 10 1345 (by linarith) hm
      (by linarith only [volume,vk,vv]) (by linarith only [hmdeg]) <;> decide

/-- The cofactor base has B(1/2) ≥ 15e and central multiplicity at most
e. Its half-height threshold is below the ordinary middle-window cap. -/
theorem cofactorHalfFibreThreshold (e : ℕ) (B m : ℝ) (he : 0 < e) (hm : 0 < m)
    (hmdeg : m ≤ e) (volume : 15*(e:ℝ) ≤ B) :
    (2/3:ℝ)/B^(1/3:ℝ) - (0.15605^2/m)^(1/3:ℝ) < 0.0652 := by
  apply halfFibreCertificate B m e 30 1 2898 (by exact_mod_cast he) hm
    (by push_cast; linarith only [volume]) (by simpa using hmdeg) <;> decide

/-- For the left base of degree six with total coordinate-line
multiplicity ten, the geometric volume and central multiplicity
inputs imply the two claimed strict numerical thresholds. -/
theorem middleExceptionalFibreThreshold (α B m : ℝ) (hm : 0 < m) (hm5 : m ≤ 5) :
    let w : ℝ := 0.15605
    let H (t : ℝ) := (α + (5-2*α)*t)/5
    let threshold (t : ℝ) := (4/3)*H t/B^(1/3:ℝ) - (w^2/m)^(1/3:ℝ)
    (45/2 ≤ B → threshold (1/2) < 0.06725) ∧
      (1.33 ≤ α → 3834/125 ≤ B → threshold (3/5) < 0.0652) := by
  intro w H threshold
  have saving : (0.1695:ℝ) ≤ (w^2/m)^(1/3:ℝ) := by
    apply cubeRootLower (by norm_num)
    apply (le_div_iff₀ hm).mpr
    dsimp only [w]
    nlinarith only [hm5]
  have bound (t h b target : ℝ) (height : H t ≤ h) (hn : 0 ≤ h) (bp : 0 < b) (cube : b^3 ≤ B)
      (margin : (4/3)*h/b-0.1695 < target) : threshold t < target := by
    have root := cubeRootLower bp.le cube
    have term : (4/3)*H t/B^(1/3:ℝ) ≤ (4/3)*h/b := by
      apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left height (by norm_num)) (bp.le.trans root)).trans
      exact div_le_div_of_nonneg_left (by positivity) bp root
    dsimp only [threshold]
    linarith only [term,saving,margin]
  constructor
  · intro base
    refine bound (1/2) (1/2) 2.823 0.06725 ?_ (by norm_num) (by norm_num)
      (by linarith only [base]) (by norm_num)
    dsimp only [H]
    linarith
  · intro hα base
    refine bound (3/5) (1367/2500) 3.13 0.0652 ?_ (by norm_num) (by norm_num)
      (by linarith only [base]) (by norm_num)
    dsimp only [H]
    linarith

/-- The prime-factor part and its switch, with the geometric
subtraction and the central multiplicity bounds as inputs. The
two heights use their own volumes on the same base surface. -/
theorem directionFibreWindowThreshold (e v : ℕ) (m : Fin 5 → Fin 2 → ℕ) (mo α : ℝ)
    (B : ℝ → ℝ) (he : 0 < e) (hm : 0 < mo) (center : mo ≤ e)
    (cyclic : ∀ i j, m (i+1) j = m i j) (vertex : 4*v ≤ 2*e)
    (plane : ∀ a : Fin 5, ∑ j : Fin 2, ∑ i ∈ univ.filter
      (fun i : Fin 5 => i ≠ a ∧ i+((j.val+1 : ℕ) : Fin 5) ≠ a), m i j ≤ e) :
    let M := ∑ j : Fin 2, ∑ i : Fin 5, m i j
    let H (t : ℝ) := (α+(5-2*α)*t)/5
    let threshold (t : ℝ) := (4/3)*H t/(B t)^(1/3:ℝ) - (0.15605^2/mo)^(1/3:ℝ)
    (e < M → mo ≤ (e:ℝ)-1) →
    (∀ t : ℝ, 0 < t → e*(12*t^3+18*t^2+3*t)-20*v*t^3-6*t^2*M ≤ B t) →
    threshold (1/2) < (if e = 6 ∧ M = 10 then 0.06725 else 0.0652) ∧
    (e = 6 → M = 10 → 1.33 ≤ α → threshold (3/5) < 0.0652) := by
  intro M H threshold sharp volume
  let k := m 0 0 + m 0 1
  obtain ⟨total,slice⟩ := fibreBoundaryOrbitSums m cyclic
  change M = 5*k at total
  have bound : 3*k ≤ e := (slice 0).symm.le.trans (plane 0)
  obtain ⟨vbound,mbound,_⟩ := fibreBoundaryMultiplicityBounds e v m cyclic vertex plane
  have vr : (v:ℝ) ≤ (e/2:ℕ) := by exact_mod_cast vbound
  have half := volume (1/2) (by norm_num)
  have halfHeight : H (1/2) = 1/2 := by dsimp [H]; ring
  by_cases ex : e = 6 ∧ M = 10
  · obtain ⟨rfl,mten⟩ := ex
    have five : mo ≤ 5 := by
      convert sharp (by omega) using 1
      norm_num
    have volHalf : (45:ℝ)/2 ≤ B (1/2) := by
      rw [mten] at half
      have three : (v:ℝ) ≤ 3 := by exact_mod_cast (by omega : v ≤ 3)
      norm_num at half
      linarith only [three,half]
    have volLate := (fibreVolumeOfBoundary 6 v M (3/5) (B (3/5)) (by norm_num) vbound mbound).1
      (volume _ (by norm_num))
    norm_num at volLate
    simp only [mten,and_self,ite_true,forall_const]
    exact ⟨(middleExceptionalFibreThreshold α _ mo hm five).1 volHalf,
      fun hα => (middleExceptionalFibreThreshold α _ mo hm five).2 hα volLate⟩
  · simp only [ex,ite_false]
    refine ⟨?_,fun h mt _ => (ex ⟨h,mt⟩).elim⟩
    change (4/3)*H (1/2)/(B (1/2))^(1/3:ℝ) - _ < _
    rw [halfHeight,show (4/3:ℝ)*(1/2) = 2/3 by norm_num]
    apply ordinaryDirectionFibreThreshold e k _ mo he bound hm center
      (fun h => sharp (total.symm ▸ h)) _ (by omega)
    rw [total] at half
    push_cast at half
    linarith only [vr,half]

end SquareFreeQuintic
