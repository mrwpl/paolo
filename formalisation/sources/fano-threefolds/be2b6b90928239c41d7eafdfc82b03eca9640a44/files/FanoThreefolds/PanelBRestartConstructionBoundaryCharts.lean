import FanoThreefolds.PanelBAmbientAlgebra
import FanoThreefolds.PanelBLinearSectionCharts
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeNonvanishingLocus
import StacksFrontier.AlgebraicGeometry.ProjTwistPowers.Clause
import Mathlib.Topology.Sets.OpenCover

section
open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
universe u
namespace FanoThreefolds.PanelB.Plucker
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The affine polynomial represented by p01 divided by the pivot. -/
noncomputable def boundaryPolynomial (k : Type u) [Field k] (t : Fin 10) :=
  matrixMinors (universal k t) 0

private theorem pivot_pattern (t : Fin 10) (ht : t ≠ 0) :
    (plus t 0 = 0 ∧ ∀ j, plus t j ≠ 1) ∨ (plus t 0 = 1 ∧ ∀ j, plus t j ≠ 0) ∨
      ((∀ j, plus t j ≠ 0) ∧ ∀ j, plus t j ≠ 1) := by
  have h : ∀ t : Fin 10, t ≠ 0 →
    (plus t 0 = 0 ∧ ∀ j, plus t j ≠ 1) ∨ (plus t 0 = 1 ∧ ∀ j, plus t j ≠ 0) ∨
      ((∀ j, plus t j ≠ 0) ∧ ∀ j, plus t j ≠ 1) := by decide
  exact h t ht

private def chartVar (t : Fin 10) (c : Fin 5) (h : c ∉ Set.range (plus t)) (i : Fin 2) :
    Variables.{u} t := ULift.up (⟨c,h⟩,i)

set_option maxHeartbeats 800000 in
/-- In each of the nine nonempty boundary charts the boundary equation is prime,
including the three charts where it is a genuine two-by-two determinant. -/
theorem prime_boundaryPolynomial (k : Type u) [Field k] (t : Fin 10) (ht : t ≠ 0) :
    Prime (boundaryPolynomial k t) := by
  let M := universal k t
  have pivot {c : Fin 5} (hc : plus t 0 = c) (i : Fin 2) :
      M i c = if i = 0 then 1 else 0 := by
    rw [← hc]
    exact Grassmannian.chartMatrix_apply_self (k := 3) (n := 5) (plus t)
      (MvPolynomial.X : Variables.{u} t → MvPolynomial (Variables.{u} t) k) i 0
  have pivot0 {c : Fin 5} (hc : plus t 0 = c) : M 0 c = 1 :=
    (pivot hc 0).trans (if_pos rfl)
  have pivot1 {c : Fin 5} (hc : plus t 0 = c) : M 1 c = 0 :=
    (pivot hc 1).trans (if_neg (by decide : (1 : Fin 2) ≠ 0))
  have free (c : Fin 5) (h : c ∉ Set.range (plus t)) (i : Fin 2) :
      M i c = X (chartVar.{u} t c h i) :=
    Grassmannian.chartMatrix_apply_of_notMem (k := 3) (n := 5) (plus t)
      (MvPolynomial.X : Variables.{u} t → MvPolynomial (Variables.{u} t) k) i h
  have nr {c : Fin 5} (h : ∀ j, plus t j ≠ c) : c ∉ Set.range (plus t) := by
    rintro ⟨j,hj⟩
    exact h j hj
  rw [boundaryPolynomial, matrixMinors_explicit]
  change Prime (M 0 0 * M 1 1 - M 0 1 * M 1 0)
  rcases pivot_pattern t ht with ⟨h0,h1⟩ | ⟨h1,h0⟩ | ⟨h0,h1⟩
  · rw [pivot0 h0,pivot1 h0,free 1 (nr h1) 1,one_mul,mul_zero,sub_zero]
    exact MvPolynomial.X_prime (R := k) (i := chartVar.{u} t 1 (nr h1) 1)
  · rw [pivot0 h1,pivot1 h1,free 0 (nr h0) 1,mul_zero,one_mul,zero_sub]
    exact (MvPolynomial.X_prime (R := k) (i := chartVar.{u} t 0 (nr h0) 1)).neg
  · let a := chartVar.{u} t 0 (nr h0)
    let b := chartVar.{u} t 1 (nr h1)
    simp only [free 0 (nr h0),free 1 (nr h1)]
    change Prime (X (a 0) * X (b 1) - X (b 0) * X (a 1) : MvPolynomial (Variables.{u} t) k)
    apply Irreducible.prime
    apply irreducible_generic_minor
    · exact fun e => (show (1 : Fin 2) ≠ 0 by decide) (congrArg (fun v : Variables.{u} t => v.down.2) e)
    · exact fun e => (show (1 : Fin 2) ≠ 0 by decide) (congrArg (fun v : Variables.{u} t => v.down.2) e)
    · exact fun e => (show (1 : Fin 5) ≠ 0 by decide) (congrArg (fun v : Variables.{u} t => v.down.1.val) e)
    · exact fun e => (show (0 : Fin 5) ≠ 1 by decide) (congrArg (fun v : Variables.{u} t => v.down.1.val) e)
    · exact fun e => (show (0 : Fin 2) ≠ 1 by decide) (congrArg (fun v : Variables.{u} t => v.down.2) e)

noncomputable def pivotZero (k : Type u) [Field k] : polyGrading k 9 1 :=
  ⟨X 0, isHomogeneous_X k 0⟩

/-- Repeating one generator lets the same chart-ring comparison be used for a single cut. -/
noncomputable abbrev boundaryForms (k : Type u) [Field k] : Fin 3 → polyGrading k 9 1 := fun _ => pivotZero k

noncomputable abbrev boundaryIdeal (k : Type u) [Field k] := linearSectionIdeal k (boundaryForms k)

theorem boundaryIdeal_eq (k : Type u) [Field k] :
    boundaryIdeal k = pluckerIdeal k ⊔ formIdeal k 1 (pivotZero k) := by
  simp [boundaryIdeal,linearSectionIdeal,boundaryForms]

theorem boundary_chart_equation (k : Type u) [Field k] (t : Fin 10) (i : Fin 3) :
    nativeSectionEquations (boundaryForms k) t i = boundaryPolynomial k t := by
  change ((chartMap k t).toRingHom.comp (dehomCoeff k t)) (X 0) = _
  rw [chartMap_dehom]
  exact MvPolynomial.aeval_X _ _

theorem boundary_chart_isDomain (k : Type u) [Field k] (t : Fin 10) (ht : t ≠ 0) :
    IsDomain Γ((boundaryIdeal k).subscheme, subschemeChart (boundaryIdeal k).subschemeι t) := by
  let D := Ideal.span (Set.range (nativeSectionEquations (boundaryForms k) t))
  have e : D = Ideal.span {boundaryPolynomial k t} := by
    have con : nativeSectionEquations (boundaryForms k) t = fun _ : Fin 3 => boundaryPolynomial k t :=
      funext (boundary_chart_equation k t)
    change Ideal.span (Set.range (nativeSectionEquations (boundaryForms k) t)) = _
    rw [con,Set.range_const]
  letI : D.IsPrime := by
    rw [e]
    exact (Ideal.span_singleton_prime (prime_boundaryPolynomial k t ht).ne_zero).mpr
      (prime_boundaryPolynomial k t ht)
  letI : IsDomain (NativeSectionRing (boundaryForms k) t) :=
    inferInstanceAs (IsDomain (MvPolynomial (Variables.{u} t) k ⧸ D))
  exact (nativeSectionChartEquiv (boundaryForms k) t).symm.toMulEquiv.isDomain _

theorem boundary_chart_isIntegral (k : Type u) [Field k] (t : Fin 10) (ht : t ≠ 0) :
    IsIntegral (subschemeChart (boundaryIdeal k).subschemeι t).toScheme := by
  letI := boundary_chart_isDomain k t ht
  exact IsIntegral.of_isIso (isAffineOpen_subschemeChart (boundaryIdeal k).subschemeι t).isoSpec.inv

end FanoThreefolds.PanelB.Plucker
end

section
open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
universe u
namespace FanoThreefolds.PanelB.Plucker
attribute [local instance] MvPolynomial.gradedAlgebra

theorem form_mem_support_iff {k : Type u} [Field k] {d : ℕ} (F : polyGrading k 9 d)
    (x : AlgebraicGeometry.Proj (polyGrading k 9)) :
    x ∈ (formIdeal k d F).support ↔ x ∉ Proj.basicOpen (polyGrading k 9) F.val := by
  classical
  change x ∈ (formIdeal k d F).support ↔ ¬ (F.val ∉ x.asHomogeneousIdeal)
  simpa only [not_not] using mem_formIdeal_support_iff d F x

private noncomputable def valueMap {k : Type u} [Field k] (c : Fin 10 → k) :=
  (Scheme.ΓSpecIso (.of k)).inv.hom.comp (MvPolynomial.eval c)

private theorem valueMap_irrelevant {k : Type u} [Field k] (c : Fin 10 → k) {a : Fin 10}
    (ha : c a = 1) :
    (HomogeneousIdeal.irrelevant (polyGrading k 9)).toIdeal.map (valueMap c) = ⊤ := by
  apply Ideal.eq_top_of_isUnit_mem _
    (Ideal.mem_map_of_mem (valueMap c)
      (HomogeneousIdeal.mem_irrelevant_of_mem (polyGrading k 9) (by decide : 0 < 1)
        (X_mem_degree_one k a)))
  change IsUnit ((Scheme.ΓSpecIso (.of k)).inv.hom ((MvPolynomial.eval c) (X a)))
  rw [MvPolynomial.eval_X,ha,map_one]
  exact isUnit_one

noncomputable def projectiveSample {k : Type u} [Field k] (c : Fin 10 → k) {a : Fin 10}
    (ha : c a = 1) : AlgebraicGeometry.Proj (polyGrading k 9) :=
  (Proj.fromOfGlobalSections (polyGrading k 9) (valueMap c) (valueMap_irrelevant c ha))
    (IsLocalRing.closedPoint k)

theorem projectiveSample_mem_basicOpen {k : Type u} [Field k] (c : Fin 10 → k) {a : Fin 10}
    (ha : c a = 1) {d : ℕ} (hd : 0 < d) (F : polyGrading k 9 d) :
    projectiveSample c ha ∈ Proj.basicOpen (polyGrading k 9) F.val ↔
      MvPolynomial.eval c F.val ≠ 0 := by
  let f := valueMap c
  let p := IsLocalRing.closedPoint k
  change p ∈ (Proj.fromOfGlobalSections (polyGrading k 9) f (valueMap_irrelevant c ha)) ⁻¹ᵁ
    Proj.basicOpen (polyGrading k 9) F.val ↔ _
  rw [Proj.fromOfGlobalSections_preimage_basicOpen _ _ _ hd F.property]
  by_cases z : MvPolynomial.eval c F.val = 0
  · have h : f F.val = 0 := by change (Scheme.ΓSpecIso (.of k)).inv.hom _ = _; rw [z,map_zero]
    simp [h,z] <;> exact id
  · have h : IsUnit (f F.val) := (isUnit_iff_ne_zero.mpr z).map (Scheme.ΓSpecIso (.of k)).inv.hom
    rw [Scheme.basicOpen_of_isUnit _ h]
    simp [z] <;> exact Opens.mem_top p

theorem projectiveSample_mem_plucker {k : Type u} [Field k] (M : Matrix (Fin 2) (Fin 5) k)
    {a : Fin 10} (ha : matrixMinors M a = 1) :
    projectiveSample (matrixMinors M) ha ∈ (pluckerIdeal k).support := by
  rw [pluckerIdeal, Scheme.IdealSheafData.support_iSup, Closeds.mem_iInf]
  intro i
  rw [form_mem_support_iff, projectiveSample_mem_basicOpen _ _ (by decide : 0 < 2)]
  have ev : MvPolynomial.eval (matrixMinors M) (pluckerQuadrics k i).val = five (matrixMinors M) i := by
    fin_cases i <;> simp [pluckerQuadrics, threeTermQuadric, five]
  simp [ev, five_on_minors]

private def sampleMatrix (k : Type u) [Field k] (boundary : Bool) : Matrix (Fin 2) (Fin 5) k :=
  ![fun _ => 1, if boundary then ![0,0,1,2,3] else ![0,1,2,3,4]]

private def sampleValues (k : Type u) [Field k] (boundary : Bool) : Fin 10 → k :=
  if boundary then ![0,1,2,3,1,2,3,1,2,1] else ![1,2,3,4,1,2,3,1,2,1]

private theorem sampleMinor (k : Type u) [Field k] (b : Bool) (t : Fin 10) :
    matrixMinors (sampleMatrix k b) t = sampleValues k b t := by
  rw [matrixMinors_explicit]
  cases b <;> fin_cases t <;> norm_num [sampleMatrix,sampleValues,pairs]

/-- An original-field point on the boundary lying in every nonempty pivot chart. -/
theorem boundary_all_pivots {k : Type u} [Field k] [CharZero k] :
    ∃ x : (boundaryIdeal k).subscheme,
      ∀ t : Fin 10, t ≠ 0 → x ∈ subschemeChart (boundaryIdeal k).subschemeι t := by
  classical
  let M := sampleMatrix k true
  have h1 : matrixMinors M 1 = 1 := (sampleMinor k true 1).trans rfl
  let x := projectiveSample (matrixMinors M) h1
  have coord (t : Fin 10) : x ∈ Proj.basicOpen (polyGrading k 9) (X t) ↔ matrixMinors M t ≠ 0 := by
    simpa using projectiveSample_mem_basicOpen (matrixMinors M) h1 Nat.one_pos
      (⟨X t,isHomogeneous_X k t⟩ : polyGrading k 9 1)
  have boundary : x ∈ (boundaryIdeal k).support := by
    rw [boundaryIdeal_eq, Scheme.IdealSheafData.support_sup]
    refine ⟨projectiveSample_mem_plucker M h1,(form_mem_support_iff (pivotZero k) x).mpr ?_⟩
    change x ∉ Proj.basicOpen (polyGrading k 9) (X 0)
    rw [coord]
    exact fun hn => hn ((sampleMinor k true 0).trans rfl)
  obtain ⟨y,hy⟩ := (show x ∈ Set.range (boundaryIdeal k).subschemeι by
    rwa [Scheme.IdealSheafData.range_subschemeι])
  refine ⟨y, fun t ht => ?_⟩
  change (boundaryIdeal k).subschemeι y ∈ Proj.basicOpen (polyGrading k 9) (X t)
  rw [hy,coord]
  rw [show matrixMinors M t = sampleValues k true t from sampleMinor k true t]
  fin_cases t <;> first | exact False.elim (ht rfl) | norm_num [sampleValues]

/-- A second original-field point lies in all ten ambient pivot charts. -/
theorem ambient_all_pivots {k : Type u} [Field k] [CharZero k] :
    ∃ x : (pluckerIdeal k).subscheme,
      ∀ t : Fin 10, x ∈ subschemeChart (pluckerIdeal k).subschemeι t := by
  let M := sampleMatrix k false
  have h0 : matrixMinors M 0 = 1 := (sampleMinor k false 0).trans rfl
  let x := projectiveSample (matrixMinors M) h0
  have hp : x ∈ (pluckerIdeal k).support := projectiveSample_mem_plucker M h0
  obtain ⟨y,hy⟩ := (show x ∈ Set.range (pluckerIdeal k).subschemeι by
    rwa [Scheme.IdealSheafData.range_subschemeι])
  refine ⟨y, fun t => ?_⟩
  change (pluckerIdeal k).subschemeι y ∈ Proj.basicOpen (polyGrading k 9) (X t)
  rw [hy]
  have h : matrixMinors M t ≠ 0 := by
    rw [show matrixMinors M t = sampleValues k false t from sampleMinor k false t]
    fin_cases t <;> norm_num [sampleValues]
  exact (projectiveSample_mem_basicOpen (matrixMinors M) h0 Nat.one_pos
    (⟨X t,isHomogeneous_X k t⟩ : polyGrading k 9 1)).mpr (by simpa using h)

end FanoThreefolds.PanelB.Plucker
end

section
open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
universe u
namespace FanoThreefolds.PanelB.Plucker
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Each of the ten ambient chart rings is the six-variable polynomial ring itself. -/
noncomputable def ambientChartEquiv (k : Type u) [Field k] (t : Fin 10) :
    MvPolynomial (Variables.{u} t) k ≃+* Γ((pluckerIdeal k).subscheme,
      subschemeChart (pluckerIdeal k).subschemeι t) :=
  ((RingHom.quotientKerEquivOfSurjective (f := (chartMap k t).toRingHom)
      (sectionChartMap_surjective k t)).symm.trans (Ideal.quotEquivOfEq (chartMap_kernel k t))).trans
    (RingHom.quotientKerEquivOfSurjective (chartPresentation_surjective _ t))

theorem ambient_chart_isIntegral (k : Type u) [Field k] (t : Fin 10) :
    IsIntegral (subschemeChart (pluckerIdeal k).subschemeι t).toScheme := by
  letI : IsDomain Γ((pluckerIdeal k).subscheme, subschemeChart (pluckerIdeal k).subschemeι t) :=
    (ambientChartEquiv k t).symm.toMulEquiv.isDomain _
  exact IsIntegral.of_isIso (isAffineOpen_subschemeChart (pluckerIdeal k).subschemeι t).isoSpec.inv

/-- Integral affine opens with a point in their common intersection glue to an integral scheme. -/
theorem integral_of_common_charts {X : Scheme.{u}} {ι : Type*} (U : ι → X.Opens)
    (C : IsOpenCover U) (hi : ∀ i, IsIntegral (U i).toScheme)
    (x : X) (hx : ∀ i, x ∈ U i) : IsIntegral X := by
  letI (i : ι) : IsIntegral (U i).toScheme := hi i
  have hpair : Pairwise (Function.onFun (fun A B : X.Opens => ¬ Disjoint A B) U) := by
    intro i j _ d
    exact d.le_bot (show x ∈ U i ⊓ U j from ⟨hx i,hx j⟩)
  letI : PreirreducibleSpace X := PreirreducibleSpace.of_isOpenCover hpair C
    (fun i => inferInstanceAs (PreirreducibleSpace (U i).toScheme))
  letI : IrreducibleSpace X := { toNonempty := ⟨x⟩ }
  let V := X.openCoverOfIsOpenCover U C
  letI (i : V.I₀) : IsReduced (V.X i) := @isReduced_of_isIntegral (U i).toScheme (hi i)
  letI : IsReduced X := IsReduced.of_openCover X V
  exact isIntegral_of_irreducibleSpace_of_isReduced X

theorem plucker_isIntegral (k : Type u) [Field k] [CharZero k] :
    IsIntegral (pluckerIdeal k).subscheme := by
  obtain ⟨x,hx⟩ := ambient_all_pivots (k := k)
  exact integral_of_common_charts _ (iSup_subschemeChart_eq_top _) (ambient_chart_isIntegral k) x hx

theorem boundary_zero_chart_bot (k : Type u) [Field k] :
    subschemeChart (boundaryIdeal k).subschemeι 0 = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  let y := (boundaryIdeal k).subschemeι x
  have mem : y ∈ (boundaryIdeal k).support :=
    (Set.ext_iff.mp (Scheme.IdealSheafData.range_subschemeι (boundaryIdeal k)) y).mp ⟨x,rfl⟩
  have inclusion : formIdeal k 1 (pivotZero k) ≤ boundaryIdeal k := by
    rw [boundaryIdeal_eq]
    exact le_sup_right
  exact (form_mem_support_iff (pivotZero k) y).mp
    (Scheme.IdealSheafData.support_antitone inclusion mem) hx

theorem boundary_isIntegral (k : Type u) [Field k] [CharZero k] :
    IsIntegral (boundaryIdeal k).subscheme := by
  let j := (boundaryIdeal k).subschemeι
  let V (t : {a : Fin 10 // a ≠ 0}) := subschemeChart j t.val
  have C : IsOpenCover V := by
    apply eq_top_iff.mpr
    intro x _
    obtain ⟨t,ht⟩ := (show IsOpenCover (subschemeChart j) from iSup_subschemeChart_eq_top j).exists_mem x
    by_cases z : t = 0
    · subst t
      change x ∈ subschemeChart (boundaryIdeal k).subschemeι 0 at ht
      rw [boundary_zero_chart_bot k] at ht
      exact ht.elim
    · exact (le_iSup V ⟨t,z⟩) ht
  obtain ⟨x,hx⟩ := boundary_all_pivots (k := k)
  exact integral_of_common_charts V C
    (fun t => boundary_chart_isIntegral k t.val t.property) x (fun t => hx t.val t.property)

end FanoThreefolds.PanelB.Plucker
end
