/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Jets.FibreCentreSchemeJets
public import SquareFreeQuintic.Geometry.Fibres.Centres.Jets.FibreCentreCoefficientIdeal
import all SquareFreeQuintic.Geometry.Fibres.Centres.Jets.FibreCentreSchemeJets
import all TauCeti.RingTheory.MvPolynomial.Dehomogenization
import TauCeti.RingTheory.MvPolynomial.HasseDeriv.Taylor
import Mathlib.Topology.Algebra.MvPolynomial

/-! Moving centred equations transported from the homogeneous coefficient limit. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Filter Finset
open scoped Topology
noncomputable section
local notation "A₅" => MvPolynomial (Fin 5) ℂ
local notation "A₄" => MvPolynomial (Fin 4) ℂ

private theorem chartCoefficientTendsto (o : ℕ → Fin 5 → ℂ) (c : Fin 5 → ℂ) (i : Fin 5)
    (lim : ∀ j, Tendsto (fun n => o n j) atTop (𝓝 (c j))) (live : c i ≠ 0)
    (P : A₅) (a : Fin 4 →₀ ℕ) :
    Tendsto (fun n => (fibreCentreSchemeChartMap (o n) i P).coeff a) atTop
      (𝓝 ((fibreCentreSchemeChartMap c i P).coeff a)) := by
  have ratios : Tendsto (fun (n : ℕ) (j : Fin 4) => o n (i.succAbove j)/o n i) atTop
      (𝓝 (fun j : Fin 4 => c (i.succAbove j)/c i)) :=
    tendsto_pi_nhds.mpr (fun j => (lim (i.succAbove j)).div (lim i) live)
  simp only [fibreCentreSchemeChartMap, AlgHom.comp_apply, coeff_taylor]
  exact (MvPolynomial.continuous_eval _).continuousAt.tendsto.comp ratios

/-- Each centred equation of the limiting chart is the coefficient limit
of equations in the actual moving charts, with a degree bound independent
of the index. The centres may move with the direction boxes. -/
theorem fibreCentreMovingChartEquation (I : ℕ → Ideal A₅) (o : ℕ → Fin 5 → ℂ) (c : Fin 5 → ℂ)
    (i : Fin 5) (lim : ∀ j, Tendsto (fun n => o n j) atTop (𝓝 (c j))) (live : c i ≠ 0)
    {p : A₄} (mem : p ∈ fibreCentreSchemeChartIdeal (fibreCentreCoefficientIdeal I) c i) :
    ∃ (d : ℕ) (G : ℕ → A₄), (∀ n, G n ∈ fibreCentreSchemeChartIdeal (I n) (o n) i ∧ (G n).totalDegree ≤ d) ∧
      ∀ a, Tendsto (fun n => (G n).coeff a) atTop (𝓝 (p.coeff a)) := by
  classical
  let φ (x : Fin 5 → ℂ) := fibreCentreSchemeChartMap x i
  obtain ⟨P,memP,img⟩ := (Ideal.mem_map_iff_of_surjective (φ c).toRingHom (centreChartSurjective c i)).mp mem
  obtain ⟨b,F,parts,converges⟩ := memP
  let d := max b P.totalDegree
  have degF (n) : (F n).totalDegree ≤ d := (parts n).2.trans (le_max_left ..)
  have degP : P.totalDegree ≤ d := le_max_right ..
  refine ⟨d,fun n => φ (o n) (F n),fun n => ⟨Ideal.mem_map_of_mem _ (parts n).1,?_⟩,fun a => ?_⟩
  · change (taylor (fun j => o n (i.succAbove j)/o n i) (TauCeti.dehomogenize i (F n))).totalDegree ≤ d
    exact (totalDegree_taylor_le ..).trans ((TauCeti.totalDegree_dehomogenize_le ..).trans (degF n))
  have eqn : φ c P = p := img
  rw [←eqn]
  let V := restrictTotalDegree (Fin 5) ℂ d
  let B := basisRestrictTotalDegree (Fin 5) ℂ d
  let ι := {s : Fin 5 →₀ ℕ // s.degree ≤ d}
  have expansion (x : Fin 5 → ℂ) (f : A₅) (df : f.totalDegree ≤ d) :
      ((φ x) f).coeff a = ∑ s : ι, f.coeff s.val * ((φ x) (B s).val).coeff a := by
    let u : V := ⟨f,(mem_restrictTotalDegree ..).mpr df⟩
    let ψ := (lcoeff ℂ a).comp ((φ x).toLinearMap.comp V.subtype)
    have h := congrArg ψ (B.sum_repr u)
    simpa only [ψ,map_sum,map_smul,B,basisRestrictTotalDegree_repr_apply,smul_eq_mul,
      LinearMap.comp_apply,lcoeff_apply,AlgHom.toLinearMap_apply,Submodule.subtype_apply,u] using h.symm
  have sumLimit := tendsto_finsetSum (univ : Finset ι)
    (fun s _ => (converges s.val).mul (chartCoefficientTendsto o c i lim live (B s).val a))
  rw [expansion c P degP]
  exact sumLimit.congr' (Eventually.of_forall fun n => (expansion (o n) (F n) (degF n)).symm)

/-- The centred equations vanish at the normalized coordinates of every
point of the original homogeneous scheme in the chosen pivot chart. -/
theorem fibreCentreChartEquationAt {I : Ideal A₅}
    (hom : ∀ F ∈ I, ∀ n, homogeneousComponent n F ∈ I) (o x : Fin 5 → ℂ) (i : Fin 5) (live : x i ≠ 0)
    (point : ∀ F ∈ I, eval x F = 0) (p : A₄) (mem : p ∈ fibreCentreSchemeChartIdeal I o i) :
    eval (fun j => x (i.succAbove j)/x i-o (i.succAbove j)/o i) p = 0 := by
  let φ := fibreCentreSchemeChartMap o i
  obtain ⟨F,memF,eqn⟩ := (Ideal.mem_map_iff_of_surjective φ.toRingHom (centreChartSurjective o i)).mp mem
  rw [←eqn]
  change eval _ (taylor (fun j => o (i.succAbove j)/o i) (TauCeti.dehomogenize i F)) = 0
  rw [eval_taylor, show (fun j => x (i.succAbove j)/x i-o (i.succAbove j)/o i) +
      (fun j => o (i.succAbove j)/o i) = (fun j => x (i.succAbove j)/x i) from funext fun _ => sub_add_cancel ..]
  rw [←aeval_eq_eval, TauCeti.aeval_dehomogenize, Fin.insertNth_one_div_eq_inv_smul i x live, aeval_eq_eval]
  conv_lhs => rw [←sum_homogeneousComponent F,map_sum]
  exact sum_eq_zero (fun n _ => by
    rw [(homogeneousComponent_isHomogeneous n F).eval_smul,point _ (hom F memF n),mul_zero])

end
end SquareFreeQuintic
