/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicProjectionFactor
public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Rulings.CubicRulingSections
public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicSpanWindow
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Classification.MinimalCubicBranchLines
import Mathlib.Tactic

/-! Existence of the five coordinate vertices on the cubic image. -/

@[expose] public section
namespace SquareFreeQuintic
open Polynomial IntermediateField Fin.NatCast
open scoped IntermediateField
noncomputable section
variable {K : Type} [Field K] [Algebra ℂ K]

private def rulingMinor {x : Fin 5 → K} (chart : CubicRulingChart x) (i j : Fin 5) :=
  chart.A i*chart.B j-chart.A j*chart.B i

private def tripleIndex (i j k : Fin 5) (ij : i≠j) (ik : i≠k) (jk : j≠k) : Fin 3 ↪ Fin 5 :=
  ⟨![i,j,k],by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all⟩

private theorem tripleFactor (D : Branch K) (full : fullProjections D 2) (chart : CubicRulingChart D.a)
    (i j k : Fin 5) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (degree : (rulingMinor chart i j).natDegree=3)
    (unit : ∀ I : Fin 3 ↪ Fin 5,∃ (l s : ℕ) (P : BiPoly 3),
      sectionEquation D I P l s ∧ Module.finrank (pairedField D I) K*s=1) :
    ∃ g : ℂ[X],g ∣ rulingMinor chart i j ∧ g ∣ rulingMinor chart i k ∧
      g ∣ rulingMinor chart j k ∧ 2≤g.natDegree := by
  let I := tripleIndex i j k ij ik jk
  obtain ⟨_,_,P,cut,deg⟩ := unit I
  let v := D.a j/D.a i
  let w := D.a k/D.a i
  have gen : adjoin ℂ (Set.range (![v,w] : Fin 2 → K))=⊤ := by
    have eqn : (fun s : Fin 2 => D.a (I s.succ)/D.a (I 0))=![v,w] := by
      funext s
      fin_cases s <;> rfl
    exact eqn ▸ (cubicSpanTripleField D full I cut deg).1
  have pair : Set.range (![v,w] : Fin 2 → K)=({v,w} : Set K) := by
    rw [Matrix.range_cons,Matrix.range_cons,Matrix.range_empty,Set.union_empty,Set.singleton_union]
  have alg : Algebra.IsAlgebraic (adjoin ℂ (Set.range (![v,w] : Fin 2 → K))) K := by rw [gen]; infer_instance
  have independent := ((IntermediateField.isAlgebraic_adjoin_iff_top.mp alg).isTranscendenceBasis_of_lift_le_trdeg_of_finite
    ℂ (![v,w] : Fin 2 → K) (by simp [full.1])).1
  have a : Transcendental ℂ v := independent.transcendental 0
  have b : Transcendental (ℂ⟮v⟯ : IntermediateField ℂ K) w := by
    have image : (![v,w] : Fin 2 → K) '' ({0} : Set (Fin 2))={v} := by simp
    rw [←image]
    apply IntermediateField.transcendental_adjoin_iff.mpr
    exact independent.transcendental_adjoin (show (1 : Fin 2)∉({0} : Set (Fin 2)) by decide)
  have relation : aeval chart.t (rulingMinor chart i j)*w=
      aeval chart.t (rulingMinor chart i k)*v+aeval chart.t (-rulingMinor chart j k) := by
    dsimp only [v,w]
    field_simp [(D.unitCoords i).1]
    simp only [rulingMinor,map_sub,map_mul,map_neg,chart.coordinates]
    ring
  obtain ⟨g,ga,gb,gc,he⟩ := cubicProjectionCommonFactor chart.t v w
    (chart.independent.transcendental 0) a b (pair ▸ gen) _ _ _ degree relation
  exact ⟨g,gc,ga,dvd_neg.mp gb,he⟩

private theorem quadraticsOnCubicMeet (g h Δ : ℂ[X]) (gd : g ∣ Δ) (hd : h ∣ Δ)
    (dg : 2≤g.natDegree) (dh : 2≤h.natDegree) (degree : Δ.natDegree=3) :
    ∃ r : ℂ,g.eval r=0 ∧ h.eval r=0 := by
  have nz := ne_zero_of_natDegree_gt (show 0<Δ.natDegree by omega)
  let p := gcd g h
  have notUnit : ¬IsUnit p := by
    intro pu
    have cp := (gcd_isUnit_iff g h).mp pu
    have dvd : g*h ∣ Δ := cp.mul_dvd gd hd
    have upper := natDegree_le_of_dvd dvd nz
    rw [natDegree_mul (ne_zero_of_dvd_ne_zero nz gd) (ne_zero_of_dvd_ne_zero nz hd)] at upper
    omega
  obtain ⟨r,root⟩ := (IsAlgClosed.splits p).exists_eval_eq_zero (fun z => notUnit (isUnit_iff_degree_eq_zero.mpr z))
  exact ⟨r,eval_eq_zero_of_dvd_of_eval_eq_zero (gcd_dvd_left ..) root,
    eval_eq_zero_of_dvd_of_eval_eq_zero (gcd_dvd_right ..) root⟩

private theorem vertexFromRows {x : Fin 5 → K} (chart : CubicRulingChart x)
    {i j k l : Fin 5} {r : ℂ}
    (δij : (rulingMinor chart i j).eval r=0)
    (δik : (rulingMinor chart i k).eval r=0) (δjk : (rulingMinor chart j k).eval r=0)
    (δil : (rulingMinor chart i l).eval r=0) (δjl : (rulingMinor chart j l).eval r=0)
    (live : ((chart.A i).eval r≠0 ∨ (chart.B i).eval r≠0) ∨
      ((chart.A j).eval r≠0 ∨ (chart.B j).eval r≠0))
    (complement : ∃ p : Fin 5,∀ m : Fin 5,m=i ∨ m=j ∨ m=k ∨ m=l ∨ m=p) :
    ∃ p : Fin 5,fibreCentreOnProjectedSurface x (Pi.single p (1:ℂ)) := by
  obtain ⟨p,items⟩ := complement
  obtain ⟨b,which,alive⟩ :
      ∃ b : Fin 5,(b=i ∨ b=j) ∧ ((chart.A b).eval r≠0 ∨ (chart.B b).eval r≠0) :=
    live.elim (fun h => ⟨i,Or.inl rfl,h⟩) (fun h => ⟨j,Or.inr rfl,h⟩)
  let y (m : Fin 5) := (chart.B b).eval r*(chart.A m).eval r-(chart.A b).eval r*(chart.B m).eval r
  have yn : y≠0 := by
    intro yz
    have z := chart.ruling_ne_zero r ((chart.B b).eval r) (-(chart.A b).eval r)
      (by simpa [y,sub_eq_add_neg,neg_mul] using yz)
    exact alive.elim (fun h => h (neg_eq_zero.mp z.2)) (fun h => h z.1)
  have zeroOfMinor (m : Fin 5) (z : (rulingMinor chart b m).eval r=0) : y m=0 := by
    simp only [rulingMinor,eval_sub,eval_mul] at z
    dsimp [y]
    linear_combination -z
  have zi : y i=0 := by
    apply zeroOfMinor
    rcases which with rfl|rfl
    · simp [rulingMinor]
    · simp only [rulingMinor,eval_sub,eval_mul] at δij ⊢
      linear_combination -δij
  have zj : y j=0 := by
    apply zeroOfMinor
    rcases which with rfl|rfl
    · exact δij
    · simp [rulingMinor]
  have zk : y k=0 := zeroOfMinor k (which.elim (fun h => h.symm ▸ δik) (fun h => h.symm ▸ δjk))
  have zl : y l=0 := zeroOfMinor l (which.elim (fun h => h.symm ▸ δil) (fun h => h.symm ▸ δjl))
  have outside (m : Fin 5) (hm : m≠p) : y m=0 := by
    rcases items m with h|h|h|h|h
    · exact h.symm ▸ zi
    · exact h.symm ▸ zj
    · exact h.symm ▸ zk
    · exact h.symm ▸ zl
    · exact (hm h).elim
  have yp : y p≠0 := by
    intro z
    apply yn
    funext m
    by_cases hm : m=p
    · simp [hm,z]
    · exact outside m hm
  have norm : (y p)⁻¹ • y=Pi.single p (1:ℂ) := by
    funext m
    by_cases hm : m=p
    · simp [hm,Pi.smul_apply,smul_eq_mul,yp]
    · simp [Pi.smul_apply,smul_eq_mul,outside m hm,Pi.single_eq_of_ne hm]
  have onY : fibreCentreOnProjectedSurface x y := by
    simpa [y,sub_eq_add_neg,neg_mul] using cubicRulingOnSurface chart r ((chart.B b).eval r) (-(chart.A b).eval r)
  refine ⟨p,fun F n h z => ?_⟩
  rw [←norm,h.aeval_smul_of_algebra,onY F n h z,smul_zero]

/-- The five-cycle makes one coordinate vertex propagate to every other one. -/
theorem cubicCoordinateVertexOrbit (D : Branch K) (p : Fin 5)
    (onVertex : fibreCentreOnProjectedSurface D.a (Pi.single p (1:ℂ))) :
    ∀ i : Fin 5,fibreCentreOnProjectedSurface D.a (Pi.single i (1:ℂ)) := by
  obtain ⟨ρ,σ,τ,π,shift,coeff,_,act⟩ := branchFiveCycle D
  have start : lineOn D.a p p := by
    intro a b F n h ev
    have eqn : Pi.single p a+Pi.single p b=(a+b) • Pi.single p (1:ℂ) := by
      funext i
      by_cases hi : i=p <;> simp [hi,Pi.smul_apply,smul_eq_mul]
    rw [eqn,h.aeval_smul_of_algebra,onVertex F n h ev,smul_zero]
  let q := ρ.symm p
  have orbit (m : ℕ) : lineOn D.a (ρ (q+(m:Fin 5))) (ρ (q+(m:Fin 5))) := by
    induction m with
    | zero => simpa [q] using start
    | succ m ih =>
      have next := moveLine D.a σ.toRingEquiv τ π coeff (fun j => (act j).2.1) _ _ ih
      simpa only [shift,Nat.cast_succ,add_assoc] using next
  intro i
  let m := ρ.symm i-q
  have eqn : ρ (q+(m.val:Fin 5))=i := by simp [m,add_sub_cancel]
  simpa only [eqn,Pi.single_zero,add_zero] using orbit m.val 1 0

/-- For the cubic with all ten q_I = 1, the left image
contains all five coordinate vertices. Ruling
determinants give the local degree obstruction. -/
theorem cubicSpanWindowCoordinateVertices (D : Branch K) (full : fullProjections D 2) {d : ℕ → ℕ}
    (mixed : MixedDegrees D 2 d) (three : d 0=3)
    (unit : ∀ I : Fin 3 ↪ Fin 5,∃ (l s : ℕ) (P : BiPoly 3),
      sectionEquation D I P l s ∧ Module.finrank (pairedField D I) K*s=1) :
    ∀ p : Fin 5,fibreCentreOnProjectedSurface D.a (Pi.single p (1:ℂ)) := by
  obtain ⟨gen,_,_⟩ := cubicSpanWindowImage D full mixed three unit
  obtain ⟨model,sections⟩ := cubicSpanWindowSections D full mixed three unit
  obtain ⟨chart⟩ := minimalCubicRulingChart D.a D.normalized.1 gen full.1 model
  obtain ⟨i,j,degree⟩ := chart.degree_three
  have ij : i≠j := by
    rintro rfl
    simp at degree
  have choosePair : ∀ i j : Fin 5,i≠j → ∃ k l,k≠i ∧ k≠j ∧ l≠i ∧ l≠j ∧ k≠l ∧
      ∃ p : Fin 5,∀ m : Fin 5,m=i ∨ m=j ∨ m=k ∨ m=l ∨ m=p := by decide
  obtain ⟨k,l,ki,kj,li,lj,_,spare⟩ := choosePair i j ij
  obtain ⟨g,gij,gik,gjk,dg⟩ := tripleFactor D full chart i j k ij ki.symm kj.symm degree unit
  obtain ⟨h,hij,hil,hjl,dh⟩ := tripleFactor D full chart i j l ij li.symm lj.symm degree unit
  obtain ⟨r,gr,hr⟩ := quadraticsOnCubicMeet g h _ gij hij dg dh degree
  obtain ⟨p,hp⟩ := vertexFromRows chart
    (eval_eq_zero_of_dvd_of_eval_eq_zero gij gr) (eval_eq_zero_of_dvd_of_eval_eq_zero gik gr)
    (eval_eq_zero_of_dvd_of_eval_eq_zero gjk gr) (eval_eq_zero_of_dvd_of_eval_eq_zero hil hr)
    (eval_eq_zero_of_dvd_of_eval_eq_zero hjl hr) (cubicRulingPairRowNonzero chart i j (sections i j ij) r) spare
  exact cubicCoordinateVertexOrbit D p hp

end
end SquareFreeQuintic
