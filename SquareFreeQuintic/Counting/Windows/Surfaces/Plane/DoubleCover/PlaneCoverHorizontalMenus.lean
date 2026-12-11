/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Surfaces.Plane.DoubleCover.PlaneCoverWindowComparison
public import SquareFreeQuintic.Geometry.Sections.Quadratic.QuadraticColumnFiniteCover
public import SquareFreeQuintic.Determinant.ShortLattice.ShortLatticeBasis
import SquareFreeQuintic.Geometry.Projections.PairedProjectionDegree
import Mathlib.Tactic

/-! Uniform horizontal columns on the plane double covers. -/

@[expose] public section
namespace SquareFreeQuintic

open MvPolynomial Matrix Finset
noncomputable section

private abbrev Spatial := MvPolynomial (Fin 2) ℂ
private abbrev Columns := Option (Fin 5 ⊕ Fin 5)

private def columnPolynomial {A B : ℕ} (e : FilteredSectionIndex 5 A B) : MvPolynomial Columns ℂ :=
  filteredSectionValue (fun i => X (some (.inl i))) (fun i => X (some (.inr i))) (X none) e

private theorem remainderIndependent {F ι : Type*} [Field F] [Algebra ℂ F] [Fintype ι]
    (E : IntermediateField ℂ F) (x : Fin 2 → F) (ind : AlgebraicIndependent ℂ x)
    (inside : ∀ i, x i ∈ E) (y : F) (outside : y ∉ E)
    (Q : ι → Polynomial Spatial) (low : ∀ i, (Q i).natDegree < 2) :
    let ev := Polynomial.eval₂AlgHom (aeval (R := ℂ) x) y (fun _ => Commute.all ..)
    LinearIndependent ℂ Q ↔ LinearIndependent ℂ (fun j => ev (Q j)) := by
  classical
  intro ev
  have test (S : Polynomial Spatial) (degree : S.natDegree < 2) (zero : ev S = 0) : S = 0 := by
    let f : Spatial →ₐ[ℂ] F := aeval x
    let g : Spatial →ₐ[ℂ] E := aeval (fun i => ⟨x i,inside i⟩)
    have val : E.val.comp g = f := by ext i; simp [f,g]
    have mem (p : Spatial) : f p ∈ E := DFunLike.congr_fun val p ▸ (g p).property
    have inj := (algebraicIndependent_iff_injective_aeval.mp ind)
    have eqn : S = Polynomial.C (S.coeff 0) + Polynomial.C (S.coeff 1)*Polynomial.X := by
      conv_lhs => rw [S.as_sum_range_C_mul_X_pow' degree]
      simp [sum_range_succ]
    have root : f (S.coeff 0) + f (S.coeff 1)*y = 0 := by
      rw [← zero]
      conv_rhs => rw [eqn]
      simp [ev,f,Polynomial.eval₂_C,Polynomial.eval₂_X]
    have van : f (S.coeff 1) = 0 := by
      by_contra live
      apply outside
      have representation : y = -f (S.coeff 0)/f (S.coeff 1) :=
        (eq_div_iff live).mpr (by linear_combination root)
      exact representation ▸ E.div_mem (E.neg_mem (mem _)) (mem _)
    have van₀ : f (S.coeff 0) = 0 := by simpa only [van,zero_mul,add_zero] using root
    rw [eqn,inj (van₀.trans (map_zero f).symm),inj (van.trans (map_zero f).symm)]
    simp
  rw [Fintype.linearIndependent_iff,Fintype.linearIndependent_iff]
  constructor
  · intro h c eqn
    apply h c
    apply test
    · apply (Polynomial.natDegree_sum_le_of_forall_le _ _ ?_).trans_lt (show 1<2 by decide)
      intro j _
      rw [Algebra.smul_def]
      change (Polynomial.C (C (c j))*Q j).natDegree ≤ 1
      exact (Polynomial.natDegree_C_mul_le ..).trans (Nat.le_of_lt_succ (low j))
    · simpa only [map_sum,map_smul] using eqn
  · intro h c eqn
    apply h c
    simpa only [map_sum,map_smul,map_zero] using congrArg ev eqn

private theorem scaledIndependent {F ι : Type*} [Field F] [Algebra ℂ F] [Fintype ι]
    {c : F} (live : c ≠ 0) (v : ι → F) :
    LinearIndependent ℂ (fun j => c*v j) ↔ LinearIndependent ℂ v := by
  rw [Fintype.linearIndependent_iff,Fintype.linearIndependent_iff]
  have eqn (s : ι → ℂ) : (∑ i, s i • (c*v i)) = c*(∑ i,s i • v i) := by
    simp only [mul_sum,Algebra.smul_def]
    apply sum_congr rfl
    intro i _
    ring
  simp only [eqn, mul_eq_zero, live, false_or]

set_option maxHeartbeats 800000 in
private theorem planeCoverColumnSpecialization (bound : ℕ)
    {F : Type} [Field F] [Algebra ℂ F] (D : Branch F) (full : fullProjections D 2)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (left : d 0=2) (plane : projectedDegree D.a 2 1)
    (cap : mixedVolume 2 d 1 1 ≤ bound) (U V : Matrix (Fin 5) (Fin 5) ℂ) :
    ∃ f : (Columns × Bool ⊕ Bool) → restrictTotalDegree (Fin 2) ℂ (2*(bound+8)+10),
      let q := monicTimeQuadratic (f (.inr false)).val (f (.inr true)).val
      let w j := Polynomial.C (f (.inl (j,false))).val + Polynomial.X*Polynomial.C (f (.inl (j,true))).val
      ∀ {a b ℓ : ℕ} (e : Fin ℓ → FilteredSectionIndex 5 a b),
        (∀ i, e i ∈ filteredSectionMenu 5 a b) →
        (LinearIndependent ℂ (fun j => (aeval w (columnPolynomial (e j))) %ₘ q) ↔
        LinearIndependent ℂ (fun j => aeval (Sum.elim D.a D.b) (shortFilteredPolynomial 1 1 U V (e j)))) := by
  classical
  let I : Fin 3 ↪ Fin 5 := Fin.castLEEmb (by decide)
  obtain ⟨l,s,P,_,sp,lc,_,row⟩ := pairedSectionExistsBounded D (Or.inl rfl) full I mixed cap
  have sEq := (planeDoubleCoverProjection D full mixed left plane I sp row).1
  subst s
  obtain ⟨M,coords,_,lin,_,_⟩ := planeDoubleCoverLineForms D full plane I
  obtain ⟨A₀,B₀,C₀,dA,dB,dC,live,root⟩ := planeDoubleCoverTimePencil D full mixed left plane I row
  let x := planeCoverChartRatios D I 0
  let e : Spatial →ₐ[ℂ] F := aeval x
  have evalC (c : ℂ) : e (C c) = algebraMap ℂ F c := by simp [e]
  let deh := TauCeti.dehomogenize (R := ℂ) (0 : Fin 3)
  have val {p : MvPolynomial (Fin 3) ℂ} {n : ℕ} (hom : p.IsHomogeneous n) :
      e (deh p) = aeval (D.a ∘ I) p := by
    have norm : D.a (I 0) = 1 := D.normalized.1
    simpa only [norm,inv_one,one_pow,one_mul] using planeCoverChartValue D I 0 hom
  let a (i : Fin 5) := deh (planeCoordinateForm M i)
  let A := deh A₀
  let B := deh B₀
  let C₁ := deh C₀
  have va (i) : e (a i) = D.a i := (val (lin i).1).trans (coords i)
  have Ap : e A ≠ 0 := (val dA).symm ▸ live
  let y := e A*D.n
  let F₀ := blockField D.a
  have inside (i) : x i ∈ F₀ :=
    F₀.div_mem (adjoinedCoordinate D.a _).property (adjoinedCoordinate D.a _).property
  have el (p : Spatial) : e p ∈ F₀ := by
    let g : Spatial →ₐ[ℂ] F₀ := aeval (fun i => ⟨x i, inside i⟩)
    have eqn : F₀.val.comp g = e := by ext i; simp [g,e]
    exact DFunLike.congr_fun eqn p ▸ (g p).property
  have out : D.n ∉ F₀ := by
    intro mem
    have two := planeDoubleCoverInputMinpoly D full mixed left plane
    let n : F₀ := ⟨D.n,mem⟩
    rw [show D.n=algebraMap F₀ F n from rfl,minpoly.eq_X_sub_C,Polynomial.natDegree_X_sub_C] at two
    omega
  have ym : y ∉ F₀ := by
    intro mem
    apply out
    have eqn := F₀.div_mem mem (el A)
    rwa [show y/e A=D.n by dsimp [y]; field_simp] at eqn
  let v (i : Fin 5) := ∏ j ∈ univ.erase i, (a j)^2
  let u (i : Fin 5) := -C (D.θ i)*A*v i
  let tran (W : Matrix (Fin 5) (Fin 5) ℂ) (p : Fin 5 → Spatial) := (W.map C).mulVec p
  let delta (p : Fin 5 → Spatial) := a 1^2*p 1-a 0^2*p 0
  let w₀ : Columns → Spatial := Option.elim' (delta u) (Sum.elim (tran U a) (tran V u))
  let w₁ : Columns → Spatial := Option.elim' (delta v) (Sum.elim (fun _ => 0) (tran V v))
  let h := bound+8
  have aDeg (i) : (a i).totalDegree ≤ 1 :=
    (TauCeti.totalDegree_dehomogenize_le ..).trans (lin i).1.totalDegree_le
  have ADeg : A.totalDegree ≤ h :=
    (TauCeti.totalDegree_dehomogenize_le ..).trans (dA.totalDegree_le.trans (by dsimp [h]; omega))
  have BDeg : B.totalDegree ≤ h :=
    (TauCeti.totalDegree_dehomogenize_le ..).trans (dB.totalDegree_le.trans (by dsimp [h]; omega))
  have CDeg : C₁.totalDegree ≤ h :=
    (TauCeti.totalDegree_dehomogenize_le ..).trans (dC.totalDegree_le.trans (by dsimp [h]; omega))
  have vDeg (i) : (v i).totalDegree ≤ 8 := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc
      (∑ j ∈ univ.erase i, ((a j)^2).totalDegree) ≤ ∑ _j ∈ univ.erase i, 2 := by
        exact sum_le_sum fun j _ => (totalDegree_pow _ _).trans (by linarith [aDeg j])
      _ = 8 := by simp [card_erase_of_mem (mem_univ i)]
  have uDeg (i) : (u i).totalDegree ≤ h+8 := by
    unfold u
    rw [← map_neg]
    exact (totalDegree_mul ..).trans (add_le_add
      ((totalDegree_mul ..).trans (by simpa only [totalDegree_C,zero_add] using ADeg)) (vDeg i))
  have transDeg (W p) {k : ℕ} (bound : ∀ i, (p i : Spatial).totalDegree ≤ k) (i) :
      (tran W p i).totalDegree ≤ k := by
    unfold tran
    rw [Matrix.mulVec, dotProduct]
    exact totalDegree_finsetSum_le (fun j _ => (totalDegree_mul ..).trans
      (by simpa only [Matrix.map_apply,totalDegree_C,zero_add] using bound j))
  have deltaDeg (p : Fin 5 → Spatial) {k : ℕ} (bound : ∀ i, (p i).totalDegree ≤ k) :
      (delta p).totalDegree ≤ k+2 := by
    unfold delta
    apply (totalDegree_sub ..).trans (max_le ?_ ?_)
    all_goals exact (totalDegree_mul ..).trans (by
      have hd : ∀ i, ((a i)^2).totalDegree ≤ 2 := fun i => (totalDegree_pow ..).trans (by linarith [aDeg i])
      linarith [hd 0,hd 1,bound 0,bound 1])
  let pack (p : Spatial) (dg : p.totalDegree ≤ 2*h+10) : restrictTotalDegree (Fin 2) ℂ (2*h+10) :=
    ⟨p,(mem_restrictTotalDegree _ _ _).mpr dg⟩
  have d₀ (j : Columns) : (w₀ j).totalDegree ≤ h+10 := by
    rcases j with _ | (i|i)
    · exact deltaDeg u uDeg
    · exact (transDeg U a aDeg i).trans (by omega)
    · exact (transDeg V u uDeg i).trans (by omega)
  have d₁ (j : Columns) : (w₁ j).totalDegree ≤ 10 := by
    rcases j with _ | (i|i)
    · exact deltaDeg v vDeg
    · simp [w₁]
    · exact (transDeg V v vDeg i).trans (by omega)
  refine ⟨fun k => match k with
    | .inl (j,false) => pack (w₀ j) ((d₀ j).trans (by omega))
    | .inl (j,true) => pack (w₁ j) ((d₁ j).trans (by omega))
    | .inr false => pack B (BDeg.trans (by omega))
    | .inr true => pack (A*C₁) ((totalDegree_mul ..).trans (by omega)),?_⟩
  let q := monicTimeQuadratic B (A*C₁)
  let w (j : Columns) := Polynomial.C (w₀ j)+Polynomial.X*Polynomial.C (w₁ j)
  change ∀ {a b ℓ : ℕ} (e : Fin ℓ → FilteredSectionIndex 5 a b),
    (∀ i, e i ∈ filteredSectionMenu 5 a b) →
    (LinearIndependent ℂ (fun j => (aeval w (columnPolynomial (e j))) %ₘ q) ↔ _)
  intro leftDeg rightDeg ℓ eIdx valid
  let ev := Polynomial.eval₂AlgHom e y (fun _ => Commute.all ..)
  have qr : q.eval₂ e.toRingHom y = 0 := by
    simp only [q,monicTimeQuadratic,Polynomial.eval₂_add,Polynomial.eval₂_mul,Polynomial.eval₂_pow,
      Polynomial.eval₂_X,Polynomial.eval₂_C,map_mul]
    change (e A*D.n)^2 + e B*(e A*D.n) + e A*e C₁ = 0
    rw [show e A = _ from val dA,show e B = _ from val dB,show e C₁ = _ from val dC]
    linear_combination (aeval (D.a ∘ I) A₀)*root
  have low (j : Fin ℓ) : ((aeval w (columnPolynomial (eIdx j))) %ₘ q).natDegree < 2 := by
    have dg : q.natDegree = 2 := by
      simpa [q,monicTimeQuadratic] using Polynomial.natDegree_quadratic (b := B) (c := A*C₁) (one_ne_zero (α := Spatial))
    have notOne : q ≠ 1 := by
      intro same
      rw [same,Polynomial.natDegree_one] at dg
      omega
    exact (Polynomial.natDegree_modByMonic_lt _ (monicTimeQuadratic_monic ..) notOne).trans_le dg.le
  have mismatch : D.n-algebraMap ℂ F (D.θ 0) ≠ 0 := by
    intro zero
    exact full.2.2.2 (sub_eq_zero.mp zero ▸ isAlgebraic_algebraMap _)
  let scale := e A*(D.n-algebraMap ℂ F (D.θ 0))*(∏ j, (D.a j)^2)
  have liveScale : scale ≠ 0 := mul_ne_zero (mul_ne_zero Ap mismatch)
    (prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (D.unitCoords j).1)
  have valB (i : Fin 5) : e (u i)+y*e (v i) = scale*D.b i := by
    have eqn := D.incidence i
    simp only [u,v,y,scale,map_mul,map_neg,evalC,map_prod,map_pow,va]
    rw [← mul_prod_erase univ (fun j => (D.a j)^2) (mem_univ i)]
    linear_combination -(e A*(∏ j ∈ univ.erase i, (D.a j)^2))*eqn
  let φ := algebraMap ℂ F
  let aa := (U.map φ).mulVec D.a
  let bb := (V.map φ).mulVec (fun i => scale*D.b i)
  let zz := D.a 1^2*(scale*D.b 1)-D.a 0^2*(scale*D.b 0)
  have definition (j) : ev (w j) = e (w₀ j)+y*e (w₁ j) := by
    simp [ev,w,Polynomial.eval₂_C,Polynomial.eval₂_X,mul_comm y]
  have inputs : ev ∘ w = Option.elim' zz (Sum.elim aa bb) := by
    funext j
    rw [Function.comp_apply,definition]
    rcases j with _ | (i|i)
    · change e (delta u)+y*e (delta v)=zz
      simp only [delta,map_sub,map_mul,map_pow,va,zz,← valB]
      ring
    · simp [w₀,w₁,tran,aa,φ,Matrix.mulVec,dotProduct,va]
    · change e (tran V u i)+y*e (tran V v i)=bb i
      simp only [tran,bb,Matrix.mulVec,dotProduct,map_sum,map_mul,Matrix.map_apply,φ,
        mul_sum,← sum_add_distrib,← valB]
      exact sum_congr rfl (fun k _ => by rw [evalC]; ring)
  have comparison (j : Fin ℓ) :
      ev ((aeval w (columnPolynomial (eIdx j))) %ₘ q) =
        scale^rightDeg * aeval (Sum.elim D.a D.b) (shortFilteredPolynomial 1 1 U V (eIdx j)) := by
    rw [show ∀ p, ev (p %ₘ q) = ev p from fun p => Polynomial.eval₂_modByMonic_eq_self_of_root qr]
    rw [comp_aeval_apply]
    change aeval (ev ∘ w) (columnPolynomial (eIdx j)) = _
    rw [inputs]
    let H := shortFilteredPolynomial 1 1 U V (eIdx j)
    have lhs : aeval (Option.elim' zz (Sum.elim aa bb)) (columnPolynomial (eIdx j)) =
        aeval (Sum.elim D.a (fun i => scale*D.b i)) H := by
      simp only [columnPolynomial,filteredSectionValue,map_mul,map_pow,map_prod,aeval_X,
        Option.elim'_none,Option.elim'_some,Sum.elim_inl,Sum.elim_inr]
      rw [aeval_eq_eval₂Hom]
      change _ = eval₂ φ _ H
      rw [shortFilteredPolynomialEval]
      simp [filteredSectionValue,aa,bb,zz,φ,map_one,one_mulVec,RingHom.mapMatrix_apply]
    rw [lhs]
    simpa only [one_mul,one_pow] using
      bidegreeEvalScale H (shortFilteredPolynomialDegree 1 1 U V _ (valid j)) D.a D.b 1 scale
  have rank : LinearIndependent ℂ (fun j => (aeval w (columnPolynomial (eIdx j))) %ₘ q) ↔
      LinearIndependent ℂ (fun j => ev ((aeval w (columnPolynomial (eIdx j))) %ₘ q)) :=
    remainderIndependent F₀ x (planeCoverChartIndependent D full I 0) inside y ym _ low
  refine rank.trans ?_
  simp only [comparison]
  exact scaledIndependent (pow_ne_zero _ liveScale) _

/-- For bounded plane double covers, independent filtered column lists
can be chosen from a finite subcollection of any prescribed family. -/
theorem planeDoubleCoverColumnFiniteCover (bound : ℕ) {I : Type*}
    (a b count : I → ℕ) (columns : (E : I) → Fin (count E) → FilteredSectionIndex 5 (a E) (b E))
    (admissible : ∀ E j, columns E j ∈ filteredSectionMenu 5 (a E) (b E)) :
    ∃ S : Finset I, ∀ (F : Type) [Field F] [Algebra ℂ F] (D : Branch F),
      fullProjections D 2 → ∀ d : ℕ → ℕ, MixedDegrees D 2 d → d 0 = 2 →
      projectedDegree D.a 2 1 → mixedVolume 2 d 1 1 ≤ bound →
      ∀ U V : Matrix (Fin 5) (Fin 5) ℂ,
        (∃ E, LinearIndependent ℂ (fun j =>
          aeval (Sum.elim D.a D.b) (shortFilteredPolynomial 1 1 U V (columns E j)))) →
        ∃ E ∈ S, LinearIndependent ℂ (fun j =>
          aeval (Sum.elim D.a D.b) (shortFilteredPolynomial 1 1 U V (columns E j))) := by
  obtain ⟨S,cover⟩ := quadraticColumnFiniteCover (τ := Fin 2) (2*(bound+8)+10)
    count (fun E j => columnPolynomial (columns E j))
  refine ⟨S,fun F _ _ D full d mixed left plane cap U V ⟨E,ind⟩ => ?_⟩
  obtain ⟨f,rank⟩ := planeCoverColumnSpecialization bound D full mixed left plane cap U V
  obtain ⟨T,mem,valid⟩ := cover f ⟨E,(rank (columns E) (admissible E)).mpr ind⟩
  exact ⟨T,mem,(rank (columns T) (admissible T)).mp valid⟩

/-- The high-degree plane double-cover row has finitely many lists of
horizontal columns, uniform in the branch and in both short bases. -/
theorem planeDoubleCoverHorizontalFiniteMenus (bound : ℕ) :
    ∃ S : Finset HorizontalSurfaceMenu, ∀ (F : Type) [Field F] [Algebra ℂ F] (D : Branch F),
      fullProjections D 2 → ∀ d : ℕ → ℕ, MixedDegrees D 2 d → d 0 = 2 →
      projectedDegree D.a 2 1 → mixedVolume 2 d 1 1 ≤ bound →
      ∀ (I : Fin 3 ↪ Fin 5) (l : ℕ) (P : BiPoly 3), sectionEquation D I P l 2 → 5 ≤ l →
      ∀ U V : Matrix (Fin 5) (Fin 5) ℂ, IsUnit U.det → IsUnit V.det →
        ∃ E ∈ S, LinearIndependent ℂ (fun j =>
          aeval (Sum.elim D.a D.b) (shortFilteredPolynomial 1 1 U V (E.columns j))) := by
  obtain ⟨S,cover⟩ := planeDoubleCoverColumnFiniteCover bound (fun E : HorizontalSurfaceMenu => E.degree*2)
    HorizontalSurfaceMenu.degree HorizontalSurfaceMenu.count HorizontalSurfaceMenu.columns HorizontalSurfaceMenu.admissible
  refine ⟨S,fun F _ _ D full d mixed left plane cap I l P row high U V hu hv => ?_⟩
  have degree : 62 ≤ mixedVolume 2 d 2 1 :=
    (planeDoubleCoverMiddleBudgets D full mixed left plane I row).2.2.2 high
  obtain ⟨_,atM⟩ := (horizontalSurfaceMenus D mixed (by linarith)).exists
  obtain ⟨E,_,ind⟩ := atM U V hu hv
  exact cover F D full d mixed left plane cap U V ⟨E,ind⟩

end
end SquareFreeQuintic
