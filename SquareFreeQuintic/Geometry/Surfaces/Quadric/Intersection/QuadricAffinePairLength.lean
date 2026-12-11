/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.QuadricChartAvoidance
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Intersection.QuadricAffineRelPrimeCoordinates
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Intersection.QuadricCoordinateEuler
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Tactic

/-! Carrying a coordinate-pair Hilbert degree into an affine polynomial chart. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset Filter Module MvPolynomial OAI.QuarticPowerFree
noncomputable section

local notation "W" => Fin 4 → ℂ
local notation "V" => Fin 5 → ℂ
local notation "B" => MvPolynomial (Fin 5) ℂ
local notation "A" => MvPolynomial (Fin 2) ℂ

private theorem homogeneousCutContainsHigh (J : Ideal B) (u : B)
    (avoids : zeroLocus ℂ (J ⊔ Ideal.span {u}) ⊆ {0}) :
    ∃ n : ℕ, ∀ d ≥ n, ∀ P : B, P.IsHomogeneous d → P ∈ J ⊔ Ideal.span {u} := by
  let I := J ⊔ Ideal.span {u}
  have rad : fibreCentreOrigin 5 ℂ ≤ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩ v hv
    have zero : v = 0 := avoids hv
    simp [zero]
  obtain ⟨n,hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg rad (IsNoetherian.noetherian _)
  exact ⟨n,fun d hd P hP => hn ((Ideal.pow_le_pow_right hd)
    (homogeneousComponent_eq_self hP ▸ fibreCentreHomogeneousPower P d))⟩

set_option maxHeartbeats 1800000 in
private theorem highPieceStable (J : Ideal B)
    (hom : ∀ P ∈ J, ∀ n, homogeneousComponent n P ∈ J) (dim : affineDimension J = 1)
    (u : B) (hu : u.IsHomogeneous 1)
    (avoids : zeroLocus ℂ (J ⊔ Ideal.span {u}) ⊆ {0}) :
    ∃ N : ℕ, (∀ n ≥ N, (finrank ℂ ((homogeneousSubmodule (Fin 5) ℂ n).map
      (Ideal.Quotient.mkₐ ℂ J).toLinearMap):ℚ) = affineDegree J) ∧
    (∀ n ≥ N, ∀ P : B, P.IsHomogeneous n → P ∈ J ⊔ Ideal.span {u}) ∧
    ∀ n ≥ N, ∀ P : B, P.IsHomogeneous n → P*u ∈ J → P ∈ J := by
  let q := Ideal.Quotient.mkₐ ℂ J
  let S (d : ℕ) := (homogeneousSubmodule (Fin 5) ℂ d).map q.toLinearMap
  let h := coordinateHilbert J
  obtain ⟨M,beyond⟩ := eventually_atTop.mp (coordinateHilbert_eventually J)
  obtain ⟨K,hK⟩ := homogeneousCutContainsHigh J u avoids
  let N := max (M+1) K
  have pdeg : h.natDegree = 1 := dim
  have form := Polynomial.eq_X_add_C_of_natDegree_le_one pdeg.le
  have rank (n : ℕ) (hn : N ≤ n) : (finrank ℂ (S n):ℚ) = affineDegree J := by
    cases n with
    | zero => dsimp [N] at hn; omega
    | succ n =>
      have hM : M ≤ n := by dsimp [N] at hn; omega
      have diff := congrArg (fun x : ℕ => (x:ℚ)) (fibreCentreGradedIncrement J hom n)
      change ((fibreCentreHilbert J n + finrank ℂ (S (n+1)) : ℕ):ℚ) =
        (fibreCentreHilbert J (n+1):ℚ) at diff
      rw [Nat.cast_add,show (fibreCentreHilbert J n:ℚ) = h.eval (n:ℚ) from beyond n hM,
        show (fibreCentreHilbert J (n+1):ℚ) = h.eval ((n+1:ℕ):ℚ) from beyond (n+1) (by omega)] at diff
      simp only [affineDegree,dim,Nat.factorial_one,Nat.cast_one,one_mul]
      change _ = h.coeff 1
      rw [form] at diff
      simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
        Nat.cast_add,Nat.cast_one] at diff
      linarith only [diff]
  refine ⟨N,rank,fun n hn => hK n ((le_max_right _ _).trans hn),fun n hn P hP hmem => ?_⟩
  let m : (B ⧸ J) →ₗ[ℂ] B ⧸ J :=
    { toFun := fun w => w*q u
      map_add' := fun a b => add_mul a b _
      map_smul' := fun a b => smul_mul_assoc a b _ }
  have graded (w : S n) : m w.val ∈ S (n+1) := by
    obtain ⟨F,deg,eq⟩ := Submodule.mem_map.mp w.property
    exact ⟨F*u,deg.mul hu,by change q (F*u) = w.val*q u; rw [map_mul,show q F=w.val from eq]⟩
  let f : S n →ₗ[ℂ] S (n+1) := (m.comp (S n).subtype).codRestrict _ graded
  have surj : Function.Surjective f := by
    intro w
    obtain ⟨F,hF,eq⟩ := Submodule.mem_map.mp w.property
    have mem := hK (n+1) (by dsimp [N] at hn; omega) F hF
    obtain ⟨G,H,hH,eqF⟩ := Ideal.mem_span_singleton_sup.mp (sup_comm J (Ideal.span {u}) ▸ mem)
    have hh := congrArg (homogeneousComponent (n+1)) eqF
    rw [map_add,hu.homogeneousComponent_mul_right,ite_eq_left (by omega),Nat.add_sub_cancel,
      homogeneousComponent_eq_self hF] at hh
    let g := homogeneousComponent n G
    refine ⟨⟨q g,Submodule.mem_map_of_mem (homogeneousComponent_isHomogeneous n G)⟩,Subtype.ext ?_⟩
    change q g*q u = w.val
    have null : q (homogeneousComponent (n+1) H) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hom H hH _)
    rw [← map_mul,← show q F=w.val from eq,← hh,map_add,null,add_zero]
  have finite (d : ℕ) : Module.Finite ℂ (S d) := by
    let _ : Module.Finite ℂ (homogeneousSubmodule (Fin 5) ℂ d) :=
      Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg ..)
    exact Module.Finite.map _ _
  let _ := finite n
  let _ := finite (n+1)
  have same : finrank ℂ (S n) = finrank ℂ (S (n+1)) := by
    exact_mod_cast (rank n hn).trans (rank (n+1) (by omega)).symm
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f) same).mpr surj
  let w : S n := ⟨q P,Submodule.mem_map_of_mem hP⟩
  have fw : f w = 0 := by
    apply Subtype.ext
    change q P*q u = 0
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  exact Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val (inj (fw.trans f.map_zero.symm)))

set_option maxHeartbeats 1900000 in
private theorem affinePairLength (I : Ideal B)
    (hom : ∀ P ∈ I, ∀ n, homogeneousComponent n P ∈ I) (φ : B →ₐ[ℂ] A)
    (kernel : ∀ P : B, ∀ d, P.IsHomogeneous d → (φ P = 0 ↔ P ∈ I))
    (U : Fin 3 → B) (grade : ∀ k, (U k).IsHomogeneous 1)
    (val : ∀ k, φ (U k) = (2 : Fin 3).insertNth (α := fun _ => A) 1 (X : Fin 2 → A) k)
    (i j : Fin 5) :
    let J := I ⊔ Ideal.span {X i,X j}
    affineDimension J = 1 →
    zeroLocus ℂ (J ⊔ Ideal.span {U 2}) ⊆ {0} →
    (finrank ℂ (A ⧸ Ideal.span {φ (X i),φ (X j)}):ℚ) = affineDegree J := by
  intro J dim avoid
  let q := Ideal.Quotient.mkₐ ℂ J
  let M : Ideal A := Ideal.span {φ (X i),φ (X j)}
  let r := Ideal.Quotient.mkₐ ℂ M
  let u := U 2
  have φu : φ u = 1 := (val 2).trans (Fin.insertNth_apply_same ..)
  have homJ : ∀ P ∈ J, ∀ n, homogeneousComponent n P ∈ J := by
    simp only [J,Ideal.span_insert,← sup_assoc]
    exact fibreCentreLinearCutHomogeneous _
      (fibreCentreLinearCutHomogeneous I hom (X i) (isHomogeneous_X _ _)) (X j) (isHomogeneous_X _ _)
  have zeroI (P : B) (hP : P ∈ I) : φ P = 0 := by
    rw [← sum_homogeneousComponent P,map_sum]
    exact sum_eq_zero fun d _ => (kernel _ d (homogeneousComponent_isHomogeneous d P)).mpr (hom P hP d)
  have contain : J ≤ RingHom.ker (r.comp φ).toRingHom := by
    apply sup_le
    · intro P hP
      change r (φ P) = 0
      rw [zeroI P hP,map_zero]
    · apply Ideal.span_le.mpr
      rintro _ (rfl|rfl)
      · exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
      · exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have lift (P : A) (d : ℕ) (bound : P.totalDegree ≤ d) :
      ∃ F : B, F.IsHomogeneous d ∧ φ F = P := by
    obtain ⟨F,hF,atChart⟩ := TauCeti.exists_isHomogeneous_dehomogenize_eq (2 : Fin 3) bound
    refine ⟨aeval U F,by simpa only [one_mul] using hF.aeval U grade,?_⟩
    rw [comp_aeval_apply,funext val]
    rw [← TauCeti.aeval_dehomogenize (2 : Fin 3) F (X : Fin 2 → A),atChart,aeval_X_left_apply]
  obtain ⟨N,rank,high,regular⟩ := highPieceStable J homJ dim u (grade 2) avoid
  have cancel (n k : ℕ) (hn : N ≤ n) (G : B) (dg : G.IsHomogeneous n) (mem : G*u^k ∈ J) : G ∈ J := by
    induction k with
    | zero => simpa only [pow_zero,mul_one] using mem
    | succ k ih =>
      have dk : (G*u^k).IsHomogeneous (n+k) := by simpa using dg.mul ((grade 2).pow k)
      have mem' : (G*u^k)*u ∈ J := by simpa only [pow_succ,mul_assoc] using mem
      exact ih (regular (n+k) (by omega) _ dk mem')
  let f := Ideal.Quotient.liftₐ J (r.comp φ) contain
  let WN := (homogeneousSubmodule (Fin 5) ℂ N).map q.toLinearMap
  let l := f.toLinearMap.domRestrict WN
  have inj : Function.Injective l := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    rintro ⟨_,⟨G,dG,rfl⟩⟩ dead
    have mem : φ G ∈ M := Ideal.Quotient.eq_zero_iff_mem.mp (show r (φ G)=0 from dead)
    rw [show M = Ideal.span {φ (X i)} ⊔ Ideal.span {φ (X j)} from Ideal.span_insert ..] at mem
    obtain ⟨a,ha,b,hb,sum⟩ := Submodule.mem_sup.mp mem
    obtain ⟨S,hS⟩ := Ideal.mem_span_singleton.mp ha
    obtain ⟨T,hT⟩ := Ideal.mem_span_singleton.mp hb
    rw [hS,hT] at sum
    let k := max S.totalDegree T.totalDegree + N
    obtain ⟨S',dS,vS⟩ := lift S k (by dsimp [k]; omega)
    obtain ⟨T',dT,vT⟩ := lift T k (by dsimp [k]; omega)
    have dg : (G*u^(k+1-N)).IsHomogeneous (k+1) := by
      have dd := dG.mul ((grade 2).pow (k+1-N))
      simpa only [one_mul,Nat.add_sub_of_le (show N ≤ k+1 by dsimp [k]; omega)] using dd
    have ds : (X i*S'+X j*T' : B).IsHomogeneous (k+1) := by
      rw [add_comm k 1]
      exact ((isHomogeneous_X ℂ i).mul dS).add ((isHomogeneous_X ℂ j).mul dT)
    have inI := (kernel _ _ (dg.sub ds)).mp (by
      rw [map_sub,map_add,map_mul,map_pow,φu,one_pow,mul_one,map_mul,map_mul,vS,vT,sum,sub_self])
    have inJ : X i*S'+X j*T' ∈ J := J.add_mem
      (J.mul_mem_right _ (Ideal.mem_sup_right (Ideal.subset_span (by simp))))
      (J.mul_mem_right _ (Ideal.mem_sup_right (Ideal.subset_span (by simp))))
    apply Subtype.ext
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact cancel N (k+1-N) le_rfl _ dG ((J.sub_mem_iff_left inJ).mp (Ideal.mem_sup_left inI))
  have onto : Function.Surjective l := by
    intro y
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨F,dF,vF⟩ := lift p (max p.totalDegree N) (le_max_left ..)
    let k := max p.totalDegree N - N
    have deg : (F.IsHomogeneous (N+k)) := by
      simpa only [k,Nat.add_sub_of_le (le_max_right p.totalDegree N)] using dF
    have step (m : ℕ) (hMN : N ≤ m) (G : B) (dG : G.IsHomogeneous (m+1)) :
        ∃ H : B, H.IsHomogeneous m ∧ r (φ H) = r (φ G) := by
      have mem := high (m+1) (by omega) G dG
      obtain ⟨H,P,hP,eq⟩ := Ideal.mem_span_singleton_sup.mp (sup_comm J (Ideal.span {u}) ▸ mem)
      have hh := congrArg (homogeneousComponent (m+1)) eq
      rw [map_add,(grade 2).homogeneousComponent_mul_right,ite_eq_left (by omega),Nat.add_sub_cancel,
        homogeneousComponent_eq_self dG] at hh
      refine ⟨homogeneousComponent m H,homogeneousComponent_isHomogeneous m H,?_⟩
      have zero : r (φ (homogeneousComponent (m+1) P)) = 0 := contain (homJ P hP _)
      rw [← hh,map_add,map_mul,φu,mul_one,map_add,zero,add_zero]
    have lower (k : ℕ) : ∀ G : B, G.IsHomogeneous (N+k) →
        ∃ H : B, H.IsHomogeneous N ∧ r (φ H) = r (φ G) := by
      induction k with
      | zero => exact fun G dG => ⟨G,dG,rfl⟩
      | succ k ih =>
        intro G dG
        obtain ⟨H,dH,valH⟩ := step (N+k) (Nat.le_add_right _ _) G dG
        obtain ⟨P,dP,valP⟩ := ih H dH
        exact ⟨P,dP,valP.trans valH⟩
    obtain ⟨H,dH,valH⟩ := lower k F deg
    refine ⟨⟨q H,Submodule.mem_map_of_mem dH⟩,?_⟩
    change r (φ H) = r p
    rw [valH,vF]
  have same := (LinearEquiv.ofBijective l ⟨inj,onto⟩).finrank_eq
  rw [← same]
  exact rank N le_rfl

private def quadricHomogeneousCoordinateForm (e : Equiv.Perm (Fin 5)) (E : W ≃ₗ[ℂ] W)
    (j : Fin 4) : B :=
  fibreCentreLinearEquation (fun i => E (Pi.basisFun ℂ (Fin 5) i ∘ cubicCommonPlaneCoordinates e) j)

private theorem quadricHomogeneousCoordinateValue (e : Equiv.Perm (Fin 5)) (E : W ≃ₗ[ℂ] W)
    (j : Fin 4) (v : V) : aeval v (quadricHomogeneousCoordinateForm e E j) =
      E (v ∘ cubicCommonPlaneCoordinates e) j := by
  let f : V →ₗ[ℂ] ℂ :=
    { toFun := fun w => E (w ∘ cubicCommonPlaneCoordinates e) j
      map_add' := by intro w z; change E ((w ∘ _) + (z ∘ _)) j = _; rw [map_add]; rfl
      map_smul' := by intro a w; change E (a • (w ∘ _)) j = _; rw [map_smul]; rfl }
  have eq := congrArg f ((Pi.basisFun ℂ (Fin 5)).sum_repr v)
  rw [quadricHomogeneousCoordinateForm,fibreCentreLinearEquation,map_sum]
  calc
    _ = ∑ k, v k * E (Pi.basisFun ℂ (Fin 5) k ∘ cubicCommonPlaneCoordinates e) j := by
      apply sum_congr rfl
      intro k _
      rw [map_mul,aeval_C,aeval_X,Algebra.algebraMap_self_apply,mul_comm]
    _ = _ := by
      simpa only [map_sum,map_smul,Pi.basisFun_repr,smul_eq_mul,f,
        LinearMap.coe_mk,AddHom.coe_mk] using eq

set_option maxHeartbeats 1000000 in
private theorem quadricCoordinatePairDegreeLower {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) (degree : projectedDegree D.a 2 2) (i j : Fin 5) (apart : i ≠ j) :
    let I := fibreCentreSurfaceIdeal D.a
    let J := I ⊔ Ideal.span {X i,X j}
    affineDimension J = 1 ∧ 2 ≤ affineDegree J := by
  intro I J
  obtain ⟨dim,T,support,_,euler⟩ := quadricLeftCoordinatePairDegree D full degree i j apart
  have hom : ∀ P ∈ J, ∀ n, homogeneousComponent n P ∈ J := by
    simp only [J,Ideal.span_insert,← sup_assoc]
    exact fibreCentreLinearCutHomogeneous _
      (fibreCentreLinearCutHomogeneous I (fibreCentreSurfaceHomogeneous D.a) (X i) (isHomogeneous_X _ _))
      (X j) (isHomogeneous_X _ _)
  obtain ⟨U,mem,_,deg⟩ := fibreCentreDegreeAssociativity J hom (h := 0) dim
  have equal : T = U := Finset.ext fun p => (support p).trans (mem p).symm
  have xNonzero : X i ∉ I := by
    rw [show I = fibreCentreSurfaceIdeal D.a from rfl,fibreCentreSurfaceEquation _ _ (isHomogeneous_X ℂ i),aeval_X]
    exact (D.unitCoords i).1
  have regular : I.colon {X i} = I := le_antisymm (fun _ h => (fibreCentreSurfacePrime D.a).mem_or_mem
    (Submodule.mem_colon_singleton.mp h) |>.resolve_right xNonzero) Ideal.le_colon
  refine ⟨dim,?_⟩
  rw [← euler,deg,← equal]
  apply Finset.sum_le_sum
  intro p _
  have e := conePairLocalEulerOfFirstRegular I (X i) (X j) regular p
  apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans (one_le_affineDegree p.asIdeal p.isPrime.ne_top))
  dsimp only at e
  rw [show (I ⊔ Ideal.span {X i}) ⊔ Ideal.span {X j} = J from by simp only [J,Ideal.span_insert,sup_assoc]] at e
  rw [e]
  have le : ((coneLocalQuotientLength J p).toNat:ℤ) -
      (coneLocalSubquotientLength (I ⊔ Ideal.span {X i}) ((I ⊔ Ideal.span {X i}).colon {X j}) p).toNat
      ≤ (coneLocalQuotientLength J p).toNat := sub_le_self _ (Int.natCast_nonneg _)
  exact_mod_cast le

set_option maxHeartbeats 1600000 in
/-- In a chart containing its support the affine coordinate-pair quotient
retains the original homogeneous degree and therefore has dimension at least two. -/
theorem quadricChartPairAffineLength {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) (degree : projectedDegree D.a 2 2)
    (h : Fin 2) (e : Equiv.Perm (Fin 5)) (c : V) (E : W ≃ₗ[ℂ] W)
    (p : Fin 2 → K) (ind : AlgebraicIndependent ℂ p) (s : K) (sn : s ≠ 0)
    (actual : ∀ k, aeval p (quadricChartCoordinate h e c E k) = s*D.a k)
    (i j : Fin 5) (apart : i ≠ j)
    (inside : ∀ v : V, v ≠ 0 → fibreCentreOnProjectedSurface D.a v →
      v i = 0 → v j = 0 → E (v ∘ cubicCommonPlaneCoordinates e) 3 ≠ 0) :
    let a := quadricChartCoordinate h e c E
    2 ≤ finrank ℂ (A ⧸ Ideal.span {a i,a j}) := by
  intro a
  let φ : B →ₐ[ℂ] A := aeval a
  let I := fibreCentreSurfaceIdeal D.a
  let J := I ⊔ Ideal.span {X i,X j}
  let U (k : Fin 3) := quadricHomogeneousCoordinateForm e E k.succ
  have grade (k : Fin 3) : (U k).IsHomogeneous 1 := fibreCentreLinearEquationHom _
  have val (k : Fin 3) : φ (U k) = (2 : Fin 3).insertNth (α := fun _ => A) 1 (X : Fin 2 → A) k := by
    apply MvPolynomial.funext
    intro x
    rw [← aeval_eq_eval,comp_aeval_apply]
    change aeval (fun i => aeval x (quadricChartCoordinate h e c E i)) (U k) = _
    rw [funext (fun i => quadricChartCoordinateValue h e c E i x),
      quadricHomogeneousCoordinateValue,cubicCommonSpaceLiftProjection,E.apply_symm_apply]
    fin_cases k
    · have eq : (2:Fin 3).succAbove (0:Fin 2) = 0 := by decide
      change x 0 = eval x ((2 : Fin 3).insertNth (α := fun _ => A) 1 X 0)
      rw [← eq,Fin.insertNth_apply_succAbove,eval_X]
    · have eq : (2:Fin 3).succAbove (1:Fin 2) = 1 := by decide
      change x 1 = eval x ((2 : Fin 3).insertNth (α := fun _ => A) 1 X 1)
      rw [← eq,Fin.insertNth_apply_succAbove,eval_X]
    · simp [quadricChartPoint]
  have criterion (G : B) (d : ℕ) (dG : G.IsHomogeneous d) : φ G = 0 ↔ G ∈ I := by
    rw [show I = fibreCentreSurfaceIdeal D.a from rfl,fibreCentreSurfaceEquation _ _ dG]
    have scale : aeval p (φ G) = s^d*aeval D.a G := by
      change aeval p (aeval a G) = _
      rw [comp_aeval_apply,show (fun k => aeval p (a k)) = s • D.a from funext actual,
        dG.aeval_smul_of_algebra,smul_eq_mul]
    constructor
    · intro zero
      rw [zero,map_zero] at scale
      exact (mul_eq_zero.mp scale.symm).resolve_left (pow_ne_zero d sn)
    · intro zero
      exact ind (by rw [map_zero,scale,zero,mul_zero])
  have avoid : zeroLocus ℂ (J ⊔ Ideal.span {U 2}) ⊆ {0} := by
    intro v hv
    change v = 0
    by_contra! nz
    have on := (surfaceConePoints D.a v).mp (zeroLocus_anti_mono (le_sup_left.trans le_sup_left) hv)
    have atI : v i = 0 := (aeval_X _ _).symm.trans (hv _ (Ideal.mem_sup_left
      (Ideal.mem_sup_right (Ideal.subset_span (by simp)))))
    have atJ : v j = 0 := (aeval_X _ _).symm.trans (hv _ (Ideal.mem_sup_left
      (Ideal.mem_sup_right (Ideal.subset_span (by simp)))))
    have atU := hv (U 2) (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    exact inside v nz on atI atJ ((quadricHomogeneousCoordinateValue e E 3 v).symm.trans atU)
  obtain ⟨dim,low⟩ := quadricCoordinatePairDegreeLower D full degree i j apart
  have length := affinePairLength I (fibreCentreSurfaceHomogeneous D.a) φ criterion U grade val i j dim avoid
  rw [show φ (X i) = a i from aeval_X a i,show φ (X j) = a j from aeval_X a j] at length
  rw [← length] at low
  exact_mod_cast low

end
end SquareFreeQuintic
