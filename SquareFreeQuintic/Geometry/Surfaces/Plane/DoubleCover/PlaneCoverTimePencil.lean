/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Plane.DoubleCover.PlaneDoubleCoverProjection
public import SquareFreeQuintic.Geometry.Surfaces.Plane.Intersection.PlaneBezoutFiltration
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Tactic

/-! The equation of the time element on the plane double cover. -/

@[expose] public section
namespace SquareFreeQuintic

open Filter Finset Module MvPolynomial
noncomputable section

local notation "Spatial" => MvPolynomial (Fin 3) ℂ

/-- The original incidence equations recover all right coordinates from
all left coordinates and the time element. -/
theorem branchLeftAndTimeGenerate {K : Type*} [Field K] [Algebra ℂ K] (D : Branch K)
    (time : Transcendental ℂ D.n) : IntermediateField.adjoin (blockField D.a) {D.n} = ⊤ := by
  let E := blockField D.a
  let T := IntermediateField.adjoin E ({D.n} : Set K)
  let S := T.restrictScalars ℂ
  have am (i : Fin 5) : D.a i ∈ S := by
    change algebraMap E K (adjoinedCoordinate D.a i) ∈ T
    exact T.algebraMap_mem _
  have tm : D.n ∈ S := IntermediateField.subset_adjoin E _ (Set.mem_singleton _)
  let q (i : Fin 5) := D.n-algebraMap ℂ K (D.θ i)
  have qm (i : Fin 5) : q i ∈ S := S.sub_mem tm (S.algebraMap_mem _)
  have live : q 0 ≠ 0 := by
    intro h
    apply time
    have e : D.n = algebraMap ℂ K (D.θ 0) := sub_eq_zero.mp h
    rw [e]
    exact isAlgebraic_algebraMap _
  have bm (i : Fin 5) : D.b i ∈ S := by
    have value : D.b i = q i/(q 0*D.a i^2) := (eq_div_iff
      (mul_ne_zero live (pow_ne_zero _ (D.unitCoords i).1))).mpr (by rw [mul_comm]; exact D.incidence i)
    rw [value]
    exact S.div_mem (qm i) (S.mul_mem (qm 0) (S.toSubalgebra.pow_mem (am i) 2))
  have gen : IntermediateField.adjoin ℂ (Set.range D.a ∪ Set.range D.b) ≤ S :=
    IntermediateField.adjoin_le_iff.mpr (by rintro _ (⟨i,rfl⟩|⟨i,rfl⟩); exacts [am i,bm i])
  rw [D.generated] at gen
  exact top_unique fun x _ => gen (show x ∈ (⊤ : IntermediateField ℂ K) from trivial)

/-- The time element on the plane double cover has minimal polynomial
of degree exactly two over the full left function field. -/
theorem planeDoubleCoverInputMinpoly {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d)
    (endPoint : d 0 = 2) (plane : projectedDegree D.a 2 1) :
    (minpoly (blockField D.a) D.n).natDegree = 2 := by
  let E := blockField D.a
  obtain ⟨v,degree,ev⟩ := surfaceLeftCompleteDegree D full mixed
  have ve : v = 1 := by exact_mod_cast tendsto_nhds_unique degree.2 plane.2
  have rank : finrank E K = 2 := by simpa only [endPoint,ve,mul_one] using ev.symm
  let _ : FiniteDimensional E K := Module.finite_of_finrank_pos (by rw [rank]; decide)
  have integral : IsIntegral E D.n := Algebra.IsIntegral.isIntegral _
  have gen := branchLeftAndTimeGenerate D full.2.2.2
  have basis := (PowerBasis.ofAdjoinSimpleEqTop integral gen).finrank
  rw [PowerBasis.ofAdjoinSimpleEqTop_dim,rank] at basis
  exact basis.symm

/-- The product of the inverse-square denominators other than the chosen coordinate. -/
def planeTimeWeight (i : Fin 3) : Spatial :=
  ∏ j ∈ univ.erase i, X j^2

private theorem planeTimeWeightHomogeneous (i : Fin 3) : (planeTimeWeight i).IsHomogeneous 4 := by
  classical
  unfold planeTimeWeight
  convert IsHomogeneous.prod (univ.erase i) _ (fun _ => 2)
    (fun j _ => isHomogeneous_X_pow (R := ℂ) j 2) using 1
  simp

/-- Clear the three inverse squares before substituting the time variable in the right block. -/
def planeClearedTimePencil (P : BiPoly 3) (θ : Fin 3 → ℂ) : Polynomial Spatial :=
  aeval (Sum.elim (fun i => Polynomial.C (X i))
    (fun i => Polynomial.C (planeTimeWeight i) *
      (Polynomial.X - Polynomial.C (C (θ i))))) P

/-- Each original right variable contributes four spatial degrees and at most one time degree. -/
theorem planeClearedTimePencilDegrees {P : BiPoly 3} {l s : ℕ} (degree : bidegree P l s)
    (θ : Fin 3 → ℂ) :
    (planeClearedTimePencil P θ).natDegree ≤ s ∧
      ∀ k, ((planeClearedTimePencil P θ).coeff k).IsHomogeneous (l+4*s) := by
  classical
  let U := planeTimeWeight
  let time (m : (Fin 3 ⊕ Fin 3) →₀ ℕ) : Polynomial ℂ :=
    ∏ i, (Polynomial.X - Polynomial.C (θ i))^(m (.inr i))
  let spatial (m : (Fin 3 ⊕ Fin 3) →₀ ℕ) : Spatial :=
    C (P.coeff m)*(∏ i, X i^(m (.inl i)))*(∏ i, U i^(m (.inr i)))
  let term (m : (Fin 3 ⊕ Fin 3) →₀ ℕ) : Polynomial Spatial :=
    Polynomial.C (spatial m) * (time m).map C
  have expansion : planeClearedTimePencil P θ = ∑ m ∈ P.support, term m := by
    unfold planeClearedTimePencil
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    apply sum_congr rfl
    intro m _
    simp only [aeval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr,term,spatial,time,U,mul_pow,
      Finset.prod_mul_distrib,Polynomial.map_prod,Polynomial.map_pow,Polynomial.map_sub,
      Polynomial.map_X,Polynomial.map_C,map_mul,map_prod,map_pow]
    rw [IsScalarTower.algebraMap_apply ℂ Spatial (Polynomial Spatial)]
    change Polynomial.C (C (P.coeff m)) * _ = _
    simp only [mul_assoc]
  rw [expansion]
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ ?_, fun k => ?_⟩
  · intro m hm
    dsimp only [term]
    refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_map_le.trans ?_)
    apply (Polynomial.natDegree_prod_le _ _).trans
    rw [← (degree m hm).2]
    apply sum_le_sum
    intro i _
    have timeDegree : ((Polynomial.X : Polynomial ℂ) - Polynomial.C (θ i)).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    simpa only [mul_one] using Polynomial.natDegree_pow_le_of_le (m (.inr i)) timeDegree
  · rw [Polynomial.finsetSum_coeff]
    apply IsHomogeneous.sum
    intro m hm
    simp only [term,Polynomial.coeff_C_mul,Polynomial.coeff_map]
    rw [mul_comm _ (C _)]
    apply IsHomogeneous.C_mul
    have left := IsHomogeneous.prod univ _ (fun i => m (.inl i))
      (fun i _ => isHomogeneous_X_pow (R := ℂ) i (m (.inl i)))
    have right := IsHomogeneous.prod univ _ (fun i => 4*m (.inr i))
      (fun i _ => (planeTimeWeightHomogeneous i).pow (m (.inr i)))
    simpa only [spatial,U,← Finset.mul_sum,(degree m hm).1,(degree m hm).2] using
      (left.C_mul (P.coeff m)).mul right

/-- Evaluate the cleared polynomial by restoring the common right factor. -/
theorem planeClearedTimePencilValue {K : Type*} [Field K] [Algebra ℂ K]
    {P : BiPoly 3} {l s : ℕ} (degree : bidegree P l s) (θ : Fin 3 → ℂ)
    (x : Fin 3 → K) (live : ∀ i, x i ≠ 0) (t : K) :
    (planeClearedTimePencil P θ).eval₂ (aeval (R := ℂ) x).toRingHom t =
      (∏ i, x i^2)^s *
        aeval (Sum.elim x (fun i => (t-algebraMap ℂ K (θ i))/x i^2)) P := by
  classical
  let f := Polynomial.eval₂AlgHom (aeval (R := ℂ) x) t (fun _ => Commute.all ..)
  change f (planeClearedTimePencil P θ) = _
  rw [planeClearedTimePencil,comp_aeval_apply]
  let u := ∏ j, x j^2
  have fc (q : Spatial) : f (Polynomial.C q) = aeval x q := Polynomial.eval₂_C ..
  have ft : f Polynomial.X = t := Polynomial.eval₂_X ..
  have var : f ∘ Sum.elim (fun i => Polynomial.C (X i))
      (fun i => Polynomial.C (planeTimeWeight i) * (Polynomial.X - Polynomial.C (C (θ i)))) =
      Sum.elim (fun i => 1*x i) (fun i => u*((t-algebraMap ℂ K (θ i))/x i^2)) := by
    funext i
    cases i with
    | inl i => simp only [Function.comp_apply,Sum.elim_inl,fc,aeval_X,one_mul]
    | inr i =>
      simp only [Function.comp_apply,Sum.elim_inr,map_mul,map_sub,fc,ft,aeval_C,
        planeTimeWeight,map_prod,map_pow,aeval_X]
      rw [show u = x i^2*(∏ j ∈ univ.erase i, x j^2) from
        (mul_prod_erase univ (fun j => x j^2) (mem_univ i)).symm]
      field_simp [live i]
  simp only [Function.comp_def] at var
  rw [var,bidegreeEvalScale P degree]
  simp [u]

private theorem planeClearedTimePencilNonzero {K : Type} [Field K] [Algebra ℂ K]
    {P : BiPoly 3} {l s : ℕ} (D : Branch K) (I : Fin 3 ↪ Fin 5) (row : sectionEquation D I P l s) :
    planeClearedTimePencil P (D.θ ∘ I) ≠ 0 := by
  classical
  let θ := D.θ ∘ I
  obtain ⟨a,b,z,_,live,den,inc,nonzero⟩ := pairedAmbientOpenPoint (r := 2) D.θ I 1
    (D.distinct.ne (I.injective.ne (by decide))) P row.1 row.2.1
  let F : Polynomial ℂ :=
    aeval (Sum.elim (fun i => Polynomial.C (a i))
      (fun i => (1-Polynomial.C (θ i)*Polynomial.X)*Polynomial.C ((a i^2)⁻¹))) P
  have value (v : ℂ) : F.eval v = aeval (Sum.elim a (fun i => (1-θ i*v)/a i^2)) P := by
    let ev := Polynomial.eval₂AlgHom (AlgHom.id ℂ ℂ) v (fun _ => Commute.all ..)
    change ev F = _
    unfold F
    rw [comp_aeval_apply]
    apply congrArg (fun u : Fin 3 ⊕ Fin 3 → ℂ => aeval u P)
    funext i
    cases i <;> simp [ev,div_eq_mul_inv]
  have flive : F ≠ 0 := by
    intro h
    have atZ : F.eval z = (1-θ 0*z)^s * eval (Sum.elim a b) P := by
      rw [value]
      have rightVars (i : Fin 3) : (1-θ i*z)/a i^2 = (1-θ 0*z)*b i := by
        apply (div_eq_iff (pow_ne_zero _ (live i))).mpr
        simpa [θ,mul_assoc,mul_comm,mul_left_comm] using (inc i).symm
      simp_rw [rightVars]
      simpa only [one_pow,one_mul,aeval_eq_eval] using
        bidegreeEvalScale P row.1 a b 1 (1-θ 0*z)
    rw [h,Polynomial.eval_zero] at atZ
    exact mul_ne_zero (pow_ne_zero _ den) nonzero atZ.symm
  intro eq
  have vanishes (v : ℂ) (vn : v ≠ 0) : F.eval v = 0 := by
    let y (i : Fin 3) := (v⁻¹-algebraMap ℂ ℂ (θ i))/a i^2
    have er := planeClearedTimePencilValue row.1 θ a live v⁻¹
    rw [eq,Polynomial.eval₂_zero] at er
    have ev : aeval (Sum.elim a y) P = 0 :=
      (mul_eq_zero.mp er.symm).resolve_left
        (pow_ne_zero _ (prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (live i)))
    have rightVars (i : Fin 3) : (1-θ i*v)/a i^2 = v*y i := by
      change (1-θ i*v)/a i^2 = v*((v⁻¹-θ i)/a i^2)
      field_simp [vn,live i]
    rw [value]
    simp_rw [rightVars]
    have scaled := bidegreeEvalScale P row.1 a y 1 v
    rw [ev,mul_zero] at scaled
    simpa only [one_mul] using scaled
  apply flive (F.eq_zero_of_infinite_isRoot ?_)
  apply (Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))).mono
  intro v hv
  exact vanishes v (by simpa using hv.2)

set_option maxHeartbeats 800000 in
/-- The actual paired section gives a quadratic equation for time whose three
coefficients are homogeneous ternary forms of degree λ+8. -/
theorem planeDoubleCoverTimePencil {K : Type} [Field K] [Algebra ℂ K]
    (D : Branch K) (full : fullProjections D 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d)
    (endPoint : d 0 = 2) (plane : projectedDegree D.a 2 1) (I : Fin 3 ↪ Fin 5)
    {l : ℕ} {P : BiPoly 3} (row : sectionEquation D I P l 2) :
    ∃ A B C₀ : Spatial, A.IsHomogeneous (l+8) ∧ B.IsHomogeneous (l+8) ∧ C₀.IsHomogeneous (l+8) ∧
      aeval (D.a ∘ I) A ≠ 0 ∧
      aeval (D.a ∘ I) A*D.n^2 + aeval (D.a ∘ I) B*D.n + aeval (D.a ∘ I) C₀ = 0 := by
  let W := planeClearedTimePencil P (D.θ ∘ I)
  let x := D.a ∘ I
  let E := blockField D.a
  let y (i : Fin 3) : E := adjoinedCoordinate D.a (I i)
  let f : Spatial →+* E := (aeval (R := ℂ) y).toRingHom
  have ⟨deg,hom⟩ := planeClearedTimePencilDegrees row.1 (D.θ ∘ I)
  change W.natDegree ≤ 2 at deg
  have hom' (k : ℕ) : (W.coeff k).IsHomogeneous (l+8) := hom k
  have ev (k : ℕ) : aeval x (W.coeff k) = algebraMap E K (f (W.coeff k)) :=
    (comp_aeval_apply y E.val _).symm
  have wLive : W ≠ 0 := planeClearedTimePencilNonzero D I row
  have live : W.map f ≠ 0 := by
    intro h
    apply wLive
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro k
    rw [Polynomial.coeff_zero]
    apply planeBranchHomogeneousFaithful D full I (hom' k)
    rw [ev,← Polynomial.coeff_map,h,Polynomial.coeff_zero,map_zero]
  have roots : W.eval₂ (aeval (R := ℂ) x).toRingHom D.n = 0 := by
    have vars (i : Fin 3) : (D.n - algebraMap ℂ K (D.θ (I i)))/x i^2 =
        (D.n - algebraMap ℂ K (D.θ 0))*D.b (I i) := by
      apply (div_eq_iff (pow_ne_zero _ (D.unitCoords _).1)).mpr
      rw [mul_right_comm]
      exact (D.incidence (I i)).symm
    rw [planeClearedTimePencilValue row.1 _ x (fun i => (D.unitCoords (I i)).1)]
    simp_rw [Function.comp_apply,vars]
    have scaled := bidegreeEvalScale P row.1 x (D.b ∘ I) 1 (D.n-algebraMap ℂ K (D.θ 0))
    rw [sectionAtGenericPoint D I P row,mul_zero] at scaled
    have van : aeval (Sum.elim x
        (fun i => (D.n-algebraMap ℂ K (D.θ 0))*D.b (I i))) P = 0 := by
      simpa only [one_mul,Function.comp_apply] using scaled
    rw [van,mul_zero]
  have root : Polynomial.aeval D.n (W.map f) = 0 := by
    rw [Polynomial.aeval_def,Polynomial.eval₂_map]
    have composed : (algebraMap E K).comp f = (aeval (R := ℂ) x).toRingHom := by
      change (E.val.comp (aeval y)).toRingHom = _
      rw [comp_aeval]
      rfl
    rw [composed]
    exact roots
  have lower := Polynomial.natDegree_le_of_dvd (minpoly.dvd E D.n root) live
  rw [planeDoubleCoverInputMinpoly D full mixed endPoint plane] at lower
  have exactDegree : (W.map f).natDegree = 2 :=
    le_antisymm (Polynomial.natDegree_map_le.trans deg) lower
  have topCoeff : aeval x (W.coeff 2) ≠ 0 := by
    rw [ev,← Polynomial.coeff_map,← exactDegree,Polynomial.coeff_natDegree]
    exact (map_ne_zero_iff _ (RingHom.injective (algebraMap E K))).mpr
      (Polynomial.leadingCoeff_ne_zero.mpr live)
  refine ⟨W.coeff 2,W.coeff 1,W.coeff 0,hom' 2,hom' 1,hom' 0,topCoeff,?_⟩
  have expansion := W.as_sum_range_C_mul_X_pow' (n := 3) (by omega)
  rw [expansion] at roots
  simp only [Finset.sum_range_succ,Finset.range_zero,sum_empty,zero_add,Polynomial.eval₂_add,
    Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_pow,Polynomial.eval₂_X,
    pow_zero,pow_one,mul_one] at roots
  linear_combination roots

/-- Cancel the common ternary factor to obtain the primitive quadratic
equation with coefficients of a common degree at most λ+8. -/
theorem planeDoubleCoverPrimitiveTimePencil {K : Type} [Field K] [Algebra ℂ K]
    (D : Branch K) (full : fullProjections D 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d)
    (endPoint : d 0 = 2) (plane : projectedDegree D.a 2 1) (I : Fin 3 ↪ Fin 5)
    {l : ℕ} {P : BiPoly 3} (row : sectionEquation D I P l 2) :
    ∃ (g : ℕ) (A B C₀ : Spatial), g ≤ l+8 ∧
      A.IsHomogeneous g ∧ B.IsHomogeneous g ∧ C₀.IsHomogeneous g ∧
      (∀ f : Spatial, f ∣ A → f ∣ B → f ∣ C₀ → IsUnit f) ∧
      aeval (D.a ∘ I) A ≠ 0 ∧
      aeval (D.a ∘ I) A*D.n^2 + aeval (D.a ∘ I) B*D.n + aeval (D.a ∘ I) C₀ = 0 := by
  obtain ⟨U,V,W,du,dv,dw,live,root⟩ := planeDoubleCoverTimePencil D full mixed endPoint plane I row
  let e := aeval (R := ℂ) (D.a ∘ I)
  let : GCDMonoid Spatial := UniqueFactorizationMonoid.toGCDMonoid _
  let G := GCDMonoid.gcd U (GCDMonoid.gcd V W)
  have gU : G ∣ U := gcd_dvd_left ..
  have gVW : G ∣ GCDMonoid.gcd V W := gcd_dvd_right ..
  obtain ⟨A,hA⟩ := gU
  obtain ⟨B,hB⟩ := gVW.trans (gcd_dvd_left ..)
  obtain ⟨C₀,hC⟩ := gVW.trans (gcd_dvd_right ..)
  change e U ≠ 0 at live
  change e U*D.n^2+e V*D.n+e W=0 at root
  rw [hA,map_mul] at live
  have eg := left_ne_zero_of_mul live
  have ea := right_ne_zero_of_mul live
  have gLive : G ≠ 0 := fun h => eg (by rw [h,map_zero])
  have aLive : A ≠ 0 := fun h => ea (by rw [h,map_zero])
  have dg : G.IsHomogeneous G.totalDegree := (hA ▸ du).of_mul_left aLive
  let g := l+8-G.totalDegree
  refine ⟨g,A,B,C₀,Nat.sub_le ..,planeHomogeneousQuotient gLive dg (hA ▸ du),
    planeHomogeneousQuotient gLive dg (hB ▸ dv),planeHomogeneousQuotient gLive dg (hC ▸ dw),
    ?_,ea,?_⟩
  · intro f fa fb fc
    have dvd : G*f ∣ G := dvd_gcd (hA.symm ▸ mul_dvd_mul_left G fa)
      (dvd_gcd (hB.symm ▸ mul_dvd_mul_left G fb) (hC.symm ▸ mul_dvd_mul_left G fc))
    apply isUnit_of_dvd_one
    apply (mul_dvd_mul_iff_left gLive).mp
    simpa only [mul_one] using dvd
  · apply mul_left_cancel₀ eg
    rw [hA,hB,hC,map_mul,map_mul,map_mul] at root
    linear_combination root

end
end SquareFreeQuintic
