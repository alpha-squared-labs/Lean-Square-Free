/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundarySlice
import Mathlib.RingTheory.Finiteness.Subalgebra

/-! The degree budget for consecutive linear and degree-h sections of a surface. -/

@[expose] public section
namespace SquareFreeQuintic
open Submodule Filter
open scoped Topology Pointwise
noncomputable section

private theorem cutDimensionStep {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    (V : Submodule ℂ A) (fg : V.FG) (q : A →ₐ[ℂ] B) (w : A) (d n : ℕ)
    (hw : w ∈ V^d) (regular : Function.Injective (w*·)) (zero : q w = 0) :
    Module.finrank ℂ (V^n : Submodule ℂ A) +
      Module.finrank ℂ ((V.map q.toLinearMap)^(d+n) : Submodule ℂ B) ≤
      Module.finrank ℂ (V^(d+n) : Submodule ℂ A) := by
  let T := V^(d+n)
  have : Module.Finite ℂ T := Module.Finite.of_fg (fg.pow _)
  let res := q.toLinearMap.comp T.subtype
  have ran : res.range = (V.map q.toLinearMap)^(d+n) := by
    rw [LinearMap.range_comp,Submodule.range_subtype,show T = V^(d+n) from rfl,Submodule.map_pow]
  let mult := (LinearMap.mulLeft ℂ w).comp (V^n : Submodule ℂ A).subtype
  have lands (z) : mult z ∈ T := by
    rw [show T = V^d*V^n from pow_add ..]
    exact mul_mem_mul hw z.property
  let M := mult.codRestrict T lands
  have inside (z) : M z ∈ res.ker := by
    change q (w*z.val) = 0
    rw [map_mul,zero,zero_mul]
  let N := M.codRestrict res.ker inside
  have inj : Function.Injective N := fun z z' eqn => Subtype.ext <| regular
    (congrArg (fun v : res.ker => (v.val.val : A)) eqn)
  have lower := LinearMap.finrank_le_finrank_of_injective inj
  have dim := res.finrank_range_add_finrank_ker
  rw [ran] at dim
  change _ + _ ≤ Module.finrank ℂ T
  omega

/-- If a degree-one cut vanishes on B and a degree-h cut is a nonzero
divisor there, every filtered piece of their common image has dimension at
most h times the surface degree. The first restriction may discard embedded
components. -/
theorem fibreBoundaryCutDegree {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ C]
    (V : Submodule ℂ A) (fg : V.FG) (one : 1 ∈ V) (e : ℕ)
    (surface : Tendsto (fun n : ℕ => 2*(Module.finrank ℂ (V^n : Submodule ℂ A) : ℝ)/(n:ℝ)^2)
      atTop (𝓝 (e:ℝ)))
    (q : A →ₐ[ℂ] B) (p : B →ₐ[ℂ] C) (x y : A) (h : ℕ) (positive : 0 < h)
    (hx : x ∈ V) (hy : y ∈ V^h) (rx : Function.Injective (x*·))
    (ry : Function.Injective (q y * ·)) (qx : q x = 0) (py : p (q y) = 0) (M : ℕ) :
    Module.finrank ℂ ((V.map (p.comp q).toLinearMap)^M : Submodule ℂ C) ≤ h*e := by
  let W := V.map q.toLinearMap
  let U := W.map p.toLinearMap
  let D (i : ℕ) := Module.finrank ℂ (V^i : Submodule ℂ A)
  let E (i : ℕ) := Module.finrank ℂ (W^i : Submodule ℂ B)
  let b := Module.finrank ℂ (U^M : Submodule ℂ C)
  have finW : W.FG := fg.map _
  have finU : U.FG := finW.map _
  have wy : q y ∈ W^h := by
    change q y ∈ (V.map q.toLinearMap)^h
    rw [←Submodule.map_pow]
    exact ⟨y,hy,rfl⟩
  have w1 : (1:B) ∈ W := ⟨1,one,map_one q⟩
  have u1 : (1:C) ∈ U := ⟨1,w1,map_one p⟩
  have step (n : ℕ) : D n + E (n+1) ≤ D (n+1) := by
    rw [Nat.add_comm n 1]
    exact cutDimensionStep V fg q x 1 n (by simpa using hx) rx qx
  have mono : Monotone E := fun i j le => by
    let : Module.Finite ℂ (W^j : Submodule ℂ B) := Module.Finite.of_fg (finW.pow j)
    exact Submodule.finrank_mono (pow_le_pow_right' (Submodule.one_le.mpr w1) le)
  have slope (k : ℕ) : b*k ≤ E (M+h*k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      let n := M+h*k
      have lower := cutDimensionStep W finW p (q y) h n wy ry py
      have : Module.Finite ℂ (U^(h+n) : Submodule ℂ C) := Module.Finite.of_fg (finU.pow _)
      have inc : b ≤ Module.finrank ℂ (U^(h+n) : Submodule ℂ C) :=
        Submodule.finrank_mono (pow_le_pow_right' (Submodule.one_le.mpr u1) (by dsimp [n]; omega))
      rw [show M+h*(k+1) = h+n by dsimp [n]; ring,Nat.mul_succ]
      exact (add_le_add ih inc).trans lower
  have block (n s : ℕ) : D n + s*E n ≤ D (n+s) := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Nat.succ_mul,←add_assoc]
      exact (add_le_add ih (mono (by omega : n ≤ n+s+1))).trans (step (n+s))
  have count (k : ℕ) : h*b*k*(k+1) ≤ 2*D (M+h*(k+1)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have inc := block (M+h*(k+1)) h
      have lo := Nat.mul_le_mul_left h (slope (k+1))
      rw [show M+h*(k+1+1) = M+h*(k+1)+h by ring]
      nlinarith only [ih,inc,lo]
  let s := M+h
  have big : Tendsto (fun k : ℕ => s+h*k) atTop atTop :=
    tendsto_atTop_mono (fun k => (Nat.le_mul_of_pos_left k positive).trans (Nat.le_add_left _ _)) tendsto_id
  have inv : Tendsto (fun k : ℕ => (k:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have growth : Tendsto (fun k : ℕ => (s:ℝ)*(k:ℝ)⁻¹+h) atTop (𝓝 (h:ℝ)) := by
    simpa using (inv.const_mul (s:ℝ)).add_const (h:ℝ)
  have upper := (surface.comp big).mul (growth.pow 2)
  have compare : (h:ℝ)*b ≤ (e:ℝ)*h^2 := le_of_tendsto_of_tendsto tendsto_const_nhds upper (by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
    have bound : (h:ℝ)*b*k*(k+1) ≤ 2*(D (s+h*k):ℝ) := by
      exact_mod_cast (show h*b*k*(k+1) ≤ 2*D (s+h*k) by rw [show s+h*k = M+h*(k+1) by dsimp [s]; ring]; exact count k)
    change (h:ℝ)*b ≤ (2*(D (s+h*k):ℝ)/((s+h*k:ℕ):ℝ)^2)*((s:ℝ)*(k:ℝ)⁻¹+h)^2
    push_cast
    have hs : 0 < (s:ℝ)+h*k := by positivity
    have eqn : (s:ℝ)*(k:ℝ)⁻¹+h = ((s:ℝ)+h*k)/k := by field_simp
    rw [eqn,div_pow]
    field_simp
    nlinarith only [bound,show (0:ℝ) ≤ h*b*k by positivity])
  have final : b ≤ h*e := by
    have hpos : (0:ℝ) < h := by exact_mod_cast positive
    exact_mod_cast ((mul_le_mul_iff_right₀ hpos).mp (by nlinarith only [compare]) : (b:ℝ) ≤ h*e)
  have image : V.map (p.comp q).toLinearMap = U := Submodule.map_comp q.toLinearMap p.toLinearMap V
  rw [image]
  exact final

private theorem boundedPowersFinite {C : Type} [CommRing C] [Algebra ℂ C]
    (U : Submodule ℂ C) (fg : U.FG) (one : 1 ∈ U) (known : ∀ z : C, ∃ m : ℕ, z ∈ U^m)
    (bound : ℕ) (dim : ∀ m : ℕ, Module.finrank ℂ (U^m : Submodule ℂ C) ≤ bound) :
    Module.Finite ℂ C ∧ Module.finrank ℂ C ≤ bound := by
  classical
  let d (m : ℕ) := Module.finrank ℂ (U^m : Submodule ℂ C)
  have attained : ∃ a, ∃ m, bound-d m = a := ⟨_,0,rfl⟩
  obtain ⟨M,hM⟩ := Nat.find_spec attained
  have maximum (i : ℕ) : d i ≤ d M := by
    have minimum := Nat.find_min' attained (show ∃ m, bound-d m = bound-d i from ⟨i,rfl⟩)
    have hi : d i ≤ bound := dim i
    have hm : d M ≤ bound := dim M
    omega
  have all : U^M = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨m,hm⟩ := known z
    by_cases le : m ≤ M
    · exact pow_le_pow_right' (Submodule.one_le.mpr one) le hm
    · have : Module.Finite ℂ (U^m : Submodule ℂ C) := Module.Finite.of_fg (fg.pow m)
      have eqn : U^M = U^m := Submodule.eq_of_le_of_finrank_le
        (pow_le_pow_right' (Submodule.one_le.mpr one) (by omega)) (maximum m)
      rwa [eqn]
  have fin : (⊤ : Submodule ℂ C).FG := all ▸ fg.pow M
  have eqn := congrArg (fun S : Submodule ℂ C => Module.finrank ℂ S) all
  exact ⟨Module.finite_def.mpr fin,(eqn.trans (finrank_top ℂ C)).symm.le.trans (dim M)⟩

private theorem weightedChartFiltration {K : Type} [Field K] [Algebra ℂ K]
    (v : Fin 5 → K) (e : ℕ) (surface : projectedDegree v 2 e) (c : Fin 5 → ℂ)
    (nonzero : ∑ i, algebraMap ℂ K (c i)*v i ≠ 0) :
    let scale := ∑ i, algebraMap ℂ K (c i)*v i
    let ev := MvPolynomial.aeval (R := ℂ) (fun i => v i / scale)
    let I := RingHom.ker ev.toRingHom
    let A := MvPolynomial (Fin 5) ℂ ⧸ I
    let z (i : Fin 5) := Ideal.Quotient.mk I (MvPolynomial.X i)
    let V := Submodule.span ℂ (Set.range z)
    (∑ i, c i • z i = 1) ∧ V.FG ∧ (1:A) ∈ V ∧
      Tendsto (fun m : ℕ => 2*(Module.finrank ℂ (V^m : Submodule ℂ A):ℝ)/(m:ℝ)^2) atTop (𝓝 (e:ℝ)) := by
  intro scale ev I A z V
  let φ : A →ₐ[ℂ] K := Ideal.kerLiftAlg ev
  have inject : Function.Injective φ := Ideal.kerLiftAlg_injective ev
  have coord (i) : φ (z i) = v i / scale := MvPolynomial.aeval_X _ _
  have identity : ∑ i, c i • z i = 1 := by
    apply inject
    calc
      φ (∑ i, c i • z i) = ∑ i, c i • φ (z i) := (map_sum φ ..).trans (Finset.sum_congr rfl fun i _ => φ.toLinearMap.map_smul _ _)
      _ = (∑ i, algebraMap ℂ K (c i)*v i) / scale := by simp only [coord,Algebra.smul_def,mul_div_assoc',Finset.sum_div]
      _ = φ 1 := (div_self nonzero).trans (map_one φ).symm
  have one : (1:A) ∈ V := by
    exact identity ▸ V.sum_mem fun i _ => V.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
  have fg : V.FG := Submodule.fg_span (Set.finite_range z)
  have ranks (m : ℕ) : Module.finrank ℂ (V^m : Submodule ℂ A) = biHilbert v (fun _ => 1) m 0 := by
    have same := biHilbertScaledImage φ inject z (fun _ => 1) v (fun _ => 1) scale⁻¹ 1 (inv_ne_zero nonzero)
      one_ne_zero (fun i => by rw [coord,div_eq_mul_inv,mul_comm]) (fun _ => by simp) m 0
    rw [←same,biHilbert,biMonomialSpanPowers,pow_zero,mul_one]
  have growth : Tendsto (fun m : ℕ => 2*(Module.finrank ℂ (V^m : Submodule ℂ A):ℝ)/(m:ℝ)^2) atTop (𝓝 (e:ℝ)) := by
    simpa only [ranks,show Nat.factorial 2 = 2 by decide,Nat.cast_ofNat] using surface.2
  exact ⟨identity,fg,one,growth⟩

private theorem chartPowerExhausts {C : Type} [CommRing C] [Algebra ℂ C]
    (I : Ideal (MvPolynomial (Fin 5) ℂ)) (f : (MvPolynomial (Fin 5) ℂ ⧸ I) →ₐ[ℂ] C)
    (surj : Function.Surjective f) :
    let z (i : Fin 5) := Ideal.Quotient.mk I (MvPolynomial.X i)
    let V := Submodule.span ℂ (Set.range z)
    let U := V.map f.toLinearMap
    (1:C) ∈ U → ∀ t : C, ∃ m : ℕ, t ∈ U^m := by
  intro z V U u1 t
  obtain ⟨a,rfl⟩ := surj t
  obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective a
  let val := f.comp (Ideal.Quotient.mkₐ ℂ I)
  change ∃ m : ℕ, val P ∈ U^m
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0,by rw [pow_zero]; exact Submodule.mem_one.mpr ⟨a,(val.commutes a).symm⟩⟩
  | add a b ha hb =>
    obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj⟩ := hb
    refine ⟨max i j,?_⟩
    rw [map_add]
    exact add_mem (pow_le_pow_right' (Submodule.one_le.mpr u1) (le_max_left i j) hi)
      (pow_le_pow_right' (Submodule.one_le.mpr u1) (le_max_right i j) hj)
  | mul_X a i ha =>
    obtain ⟨n,hn⟩ := ha
    refine ⟨n+1,?_⟩
    rw [map_mul,pow_succ]
    exact mul_mem_mul hn (show val (MvPolynomial.X i) ∈ U from ⟨z i,Submodule.subset_span (Set.mem_range_self i),rfl⟩)

/-- On an affine chart of the actual projected surface, every proper
linear and degree-h pair, after discarding torsion along the second
section, has a finite intersection algebra of dimension at most h e.
The chart is normalized by the fixed linear form with coefficients c. -/
theorem fibreBoundarySurfaceCutDegree {K B C : Type} [Field K] [Algebra ℂ K]
    [CommRing B] [CommRing C] [Algebra ℂ B] [Algebra ℂ C]
    (v : Fin 5 → K) (e : ℕ) (surface : projectedDegree v 2 e) (c : Fin 5 → ℂ)
    (nonzero : ∑ i, algebraMap ℂ K (c i)*v i ≠ 0) :
    let scale := ∑ i, algebraMap ℂ K (c i)*v i
    let ev := MvPolynomial.aeval (R := ℂ) (fun i => v i / scale)
    let I := RingHom.ker ev.toRingHom
    let A := MvPolynomial (Fin 5) ℂ ⧸ I
    let z (i : Fin 5) := Ideal.Quotient.mk I (MvPolynomial.X i)
    let V := Submodule.span ℂ (Set.range z)
    ∀ (q : A →ₐ[ℂ] B) (p : B →ₐ[ℂ] C), Function.Surjective (p.comp q) →
      ∀ (x y : A) (h : ℕ), 0 < h → x ∈ V → y ∈ V^h →
      x ≠ 0 → Function.Injective (q y * ·) → q x = 0 → p (q y) = 0 →
      Module.Finite ℂ C ∧ Module.finrank ℂ C ≤ h*e := by
  intro scale ev I A z V q p surj x y h hd hx hy nx reg qx py
  have prime : I.IsPrime := RingHom.ker_isPrime _
  obtain ⟨_,fg,one,growth⟩ := weightedChartFiltration v e surface c nonzero
  let f := p.comp q
  let U := V.map f.toLinearMap
  have u1 : (1:C) ∈ U := ⟨1,one,map_one f⟩
  have known := chartPowerExhausts I f surj u1
  exact boundedPowersFinite U (fg.map _) u1 known (h*e)
    (fibreBoundaryCutDegree V fg one e growth q p x y h hd hx hy (mul_right_injective₀ nx) reg qx py)

end
end SquareFreeQuintic
