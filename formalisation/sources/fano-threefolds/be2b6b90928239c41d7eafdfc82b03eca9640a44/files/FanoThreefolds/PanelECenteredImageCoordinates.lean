import FanoThreefolds.PanelEProjectionCoefficients
import FanoThreefolds.PanelECompleteSystem
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.HypersurfaceSmooth
import StacksFrontier.AlgebraicGeometry.Divisors.Reflexive.SpanRestrictInvertible
import StacksFrontier.AlgebraicGeometry.Constructions.ProjChartCocycleMatch
import StacksFrontier.AlgebraicGeometry.SectionProduct.PullbackUnitComparisonSection
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.TwistGlobalSectionsPolynomial


open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection degreeSectionHom)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff X_mem_one)
open Stacks.ProjectiveChart

universe u
namespace FanoThreefolds.PanelE
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem centeredPresentation_C {k : Type u} [Field k] {m : ℕ} {Y : Scheme.{u}}
    (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k m)) (j : Fin (m+1)) (r : k) :
    chartPresentation i j (MvPolynomial.C r) =
      (projectionChartCoefficients (i ≫ projToSpecCoeff k m) (subschemeChart i j)).hom r := by
  rw [chartPresentation_C]
  let p := i ≫ projToSpecCoeff k m
  let U := subschemeChart i j
  have e : p.appTop ≫ Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op = p.appLE ⊤ U le_top := by
    rw [← appLE_top_top_eq_appTop p (by simp)]
    exact p.appLE_map _ _
  exact (ConcreteCategory.congr_hom e ((Scheme.ΓSpecIso (.of k)).inv r)).symm

/-- The ordinary affine coordinates on the image chart, translated by their
values in the ground field. The omitted homogeneous coordinate is the pivot. -/
noncomputable def centeredImageCoords {k : Type u} [Field k] {m : ℕ} {Y : Scheme.{u}}
    (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k m)) (j : Fin (m+1))
    (c : Fin m → k) (a : Fin m) : Γ(Y,subschemeChart i j) :=
  chartPresentation i j (MvPolynomial.X a) -
    (projectionChartCoefficients (i ≫ projToSpecCoeff k m) (subschemeChart i j)).hom (c a)

/-- Values of all nonpivot affine coordinates at the given rational point. -/
noncomputable def imageCoordinateValues {k : Type u} [Field k] {m : ℕ} {Y : Scheme.{u}}
    (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k m)) (j : Fin (m+1))
    (y : Spec (.of k) ⟶ Y) (inside : ⊤ ≤ y ⁻¹ᵁ subschemeChart i j) (a : Fin m) : k :=
  (y.appLE (subschemeChart i j) ⊤ inside ≫ (Scheme.ΓSpecIso (.of k)).hom).hom
    (chartPresentation i j (MvPolynomial.X a))

private theorem centered_affine_surjection {k R : Type*} [Field k] [CommRing R] [Algebra k R]
    {m : ℕ} (f : MvPolynomial (Fin m) k →+* R) (onto : Function.Surjective f)
    (cst : ∀ t, f (MvPolynomial.C t) = algebraMap k R t) (c : Fin m → k) :
    Algebra.adjoin k (Set.range (fun a : Fin m => f (MvPolynomial.X a) - algebraMap k R (c a))) = ⊤ := by
  let S := Algebra.adjoin k (Set.range (fun a : Fin m => f (MvPolynomial.X a) - algebraMap k R (c a)))
  have incl (a : Fin m) : f (MvPolynomial.X a) ∈ S := by
    have h : f (MvPolynomial.X a) - algebraMap k R (c a) ∈ S := Algebra.subset_adjoin ⟨a,rfl⟩
    exact (sub_add_cancel (f (MvPolynomial.X a)) (algebraMap k R (c a))) ▸
      S.add_mem h (S.algebraMap_mem (c a))
  have member (p : MvPolynomial (Fin m) k) : f p ∈ S := by
    induction p using MvPolynomial.induction_on with
    | C t => exact (cst t).symm ▸ S.algebraMap_mem t
    | add p q hp hq => exact (f.map_add p q).symm ▸ S.add_mem hp hq
    | mul_X p a hp => exact (f.map_mul p (MvPolynomial.X a)).symm ▸ S.mul_mem hp (incl a)
  apply top_unique
  intro x _
  obtain ⟨p,rfl⟩ := onto x
  exact member p

/-- All translates generate the coordinate ring of the actual scheme chart. -/
theorem centeredImageCoords_generate {k : Type u} [Field k] {m : ℕ} {Y : Scheme.{u}}
    (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k m)) [IsClosedImmersion i]
    (j : Fin (m+1)) (c : Fin m → k) :
    letI := (projectionChartCoefficients (i ≫ projToSpecCoeff k m) (subschemeChart i j)).hom.toAlgebra
    Algebra.adjoin k (Set.range (centeredImageCoords i j c)) = ⊤ := by
  let R : Type u := Γ(Y,subschemeChart i j)
  letI : Algebra k R := (projectionChartCoefficients (i ≫ projToSpecCoeff k m) _).hom.toAlgebra
  exact centered_affine_surjection (R := R) (chartPresentation i j) (chartPresentation_surjective i j)
    (centeredPresentation_C i j) c

private theorem chart_restriction_zero_imp_zero {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (L : Y.Modules) [Stacks.Ample.IsInvertibleModule Y L] (U : Y.Opens) [hne : Nonempty U]
    (v : Γ(L,⊤)) (van : L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op v = 0) : v = 0 := by
  by_contra nz
  apply Stacks.AlgebraicGeometry.ReflexiveModules.Γgerm_genericPoint_ne_zero_of_ne_zero L nz
  have mem : genericPoint Y ∈ U :=
    ((genericPoint_spec Y).mem_open_set_iff U.isOpen).mpr
      ⟨(Classical.choice hne).1,trivial,(Classical.choice hne).2⟩
  have e := L.presheaf.Γgerm_res_apply (i := homOfLE (le_top : U ≤ ⊤)) (genericPoint Y) mem v
  exact e.symm.trans ((congrArg (fun w => L.presheaf.germ U (genericPoint Y) mem w) van).trans
    (map_zero _))

set_option maxHeartbeats 650000 in
/-- The actual restriction of a homogeneous linear section to the image chart
is its dehomogenized function times the restricted pivot section. -/
theorem imageLinearForm_on_standardChart {k : Type u} [Field k] {m : ℕ} {Y : Scheme.{u}}
    (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k m)) (j : Fin (m+1))
    (F : polyGrading k m 1) :
    let L : (AlgebraicGeometry.Proj (polyGrading k m)).Modules := twistingSheaf (polyGrading k m) 1
    let M := (Scheme.Modules.pullback i).obj L
    let U := subschemeChart i j
    let res := M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
    res (pullbackGlobalSections i L (degreeSection (polyGrading k m) 1 F)) =
      chartPresentation i j (dehomCoeff k j F.val) •
        res (pullbackGlobalSections i L (degreeSection (polyGrading k m) 1
          ⟨MvPolynomial.X j,X_mem_one k m j⟩)) := by
  intro L M U res
  let V := AlgebraicGeometry.Proj.basicOpen (polyGrading k m) (MvPolynomial.X j)
  have shrink (v : Γ(L,⊤)) :
      res (pullbackGlobalSections i L v) =
        pullbackSectionHom i L V U le_rfl (L.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op v) := by
    rw [Stacks.PullbackUnitComparisonSection.pullbackGlobalSections_eq_pullbackSectionHom i L (by simp)]
    exact (Stacks.AlgebraicGeometry.ProjChartCocycleMatch.resTop_pullbackSectionHom i L ⊤
      (by simp) (by simp) (le_top : U ≤ ⊤) v).trans
        (pullbackSectionHom_map i L ⊤ V le_top U le_rfl (by simp) v).symm
  rw [shrink,shrink]
  have ratio := Stacks.AlgebraicGeometry.ProjChartCocycleMatch.resTop_degreeSection_eq_smul
    (polyGrading k m) F.property (X_mem_one k m j)
  let jF : polyGrading k m 1 := ⟨MvPolynomial.X j,X_mem_one k m j⟩
  have eqn :
      L.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (degreeSection (polyGrading k m) 1 F) =
      sectionsChartEquiv k j (dehomCoeff k j F.val) •
      L.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (degreeSection (polyGrading k m) 1 jF) := by
    rw [sectionsChartEquiv_dehomCoeff k j 1 F.val (by simpa using F.property)]
    exact ratio
  rw [eqn,pullbackSectionHom_smul,Scheme.Hom.appLE_eq_app] <;> rfl

private theorem imageForm_zero_of_chart {k : Type u} [Field k] {m : ℕ} {Y : Scheme.{u}}
    [IsIntegral Y] [IsLocallyNoetherian Y]
    (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k m)) (j : Fin (m+1))
    [Nonempty (subschemeChart i j)]
    (nd : Function.Injective (pullbackSectionTop i (twistingSheaf (polyGrading k m) 1)))
    (F : polyGrading k m 1) (hz : chartPresentation i j (dehomCoeff k j F.val) = 0) :
    F = 0 := by
  let L : (AlgebraicGeometry.Proj (polyGrading k m)).Modules := twistingSheaf (polyGrading k m) 1
  let M := (Scheme.Modules.pullback i).obj L
  letI : Stacks.Ample.IsInvertibleModule (AlgebraicGeometry.Proj (polyGrading k m)) L :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
      (polyGrading k m) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k m) 1
  letI : Stacks.Ample.IsInvertibleModule Y M := isInvertible_pullbackObj i L
  let s := degreeSection (polyGrading k m) 1 F
  have vanish := imageLinearForm_on_standardChart i j F
  have localzero : M.presheaf.map (homOfLE (le_top : subschemeChart i j ≤ ⊤)).op
      (pullbackGlobalSections i L s) = 0 := vanish.trans (by rw [hz,zero_smul])
  have z := chart_restriction_zero_imp_zero M (subschemeChart i j) _ localzero
  have sectionZero : s = 0 := nd
    ((pullbackGlobalSections_eq_pullbackSectionTop i L s).symm.trans
      (z.trans (pullbackSectionTop_zero i L).symm))
  exact Stacks.ProjectiveSpace.Cohomology.injective_degreeSection k m 1
    (sectionZero.trans (map_zero (degreeSectionHom (polyGrading k m) 1)).symm)

private theorem image_sum_zero {P R : Type*} [CommRing P] [CommRing R] {m : ℕ}
    (f : P →+* R) (F : P) (b : Fin m → P) (v : Fin m → R)
    (rep : F = ∑ a, b a) (each : ∀ a, f (b a) = v a) (rel : ∑ a, v a = 0) : f F = 0 := by
  calc
    f F = f (∑ a, b a) := congrArg (fun x : P => f x) rep
    _ = ∑ a, f (b a) := map_sum f b Finset.univ
    _ = ∑ a, v a := Finset.sum_congr rfl (fun a _ => each a)
    _ = 0 := rel

private theorem map_translated_monomial {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (r x c j : A) :
    φ (r * (x - c * j)) = φ r * (φ x - φ c * φ j) :=
  (φ.map_mul r (x - c * j)).trans <|
    congrArg (fun z : B => φ r * z) <|
      (φ.map_sub x (c * j)).trans (congrArg (fun z : B => φ x - z) (φ.map_mul c j))

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
private theorem centered_polynomial_recovers_coefficient {k : Type*} [Field k] {m : ℕ}
    (j : Fin (m+1)) (c r : Fin m → k)
    (zero : (∑ l : Fin m, MvPolynomial.C (r l) *
      (MvPolynomial.X (j.succAbove l) - MvPolynomial.C (c l) * MvPolynomial.X j) :
        MvPolynomial (Fin (m+1)) k) = 0) (a : Fin m) : r a = 0 := by
  classical
  let term (l : Fin m) : MvPolynomial (Fin (m+1)) k := MvPolynomial.C (r l) *
    (MvPolynomial.X (j.succAbove l) - MvPolynomial.C (c l) * MvPolynomial.X j)
  let u : Fin (m+1) → k := fun l => if l = j.succAbove a then 1 else 0
  let ev : MvPolynomial (Fin (m+1)) k →+* k := MvPolynomial.eval u
  have constant (v : k) : ev (MvPolynomial.C v) = v := MvPolynomial.eval_C (f := u) v
  have variableVal (v : Fin (m+1)) : ev (MvPolynomial.X v) = u v := MvPolynomial.eval_X (f := u) v
  have val (l : Fin m) : ev (term l) = r l * (u (j.succAbove l) - c l * u j) := by
    exact (map_translated_monomial ev (MvPolynomial.C (r l)) (MvPolynomial.X (j.succAbove l))
      (MvPolynomial.C (c l)) (MvPolynomial.X j)).trans
      (congrArg₂ (fun x y : k => x * y) (constant (r l))
        (congrArg₂ (fun x y : k => x - y) (variableVal (j.succAbove l))
          (congrArg₂ (fun x y : k => x * y) (constant (c l)) (variableVal j))))
  have forward : (∑ l : Fin m, ev (term l)) = r a := by
    calc
      _ = ev (term a) := Finset.sum_eq_single a (by
        intro l _ ne
        have h : j.succAbove l ≠ j.succAbove a := fun eq => ne (j.succAbove_right_injective eq)
        rw [val]
        simp only [u,if_neg h,if_neg (j.ne_succAbove a),mul_zero,sub_zero]) (by simp)
      _ = r a := by
        rw [val]
        simp only [u,if_pos rfl,if_neg (j.ne_succAbove a),mul_zero,sub_zero,mul_one]
  have imageZero : ev (∑ l : Fin m, term l) = 0 :=
    (congrArg (fun P : MvPolynomial (Fin (m+1)) k => ev P) zero).trans ev.map_zero
  exact forward.symm.trans ((map_sum ev term Finset.univ).symm.trans imageZero)

set_option maxHeartbeats 800000 in
/-- A relation between translated coordinates would give a genuine homogeneous
linear form through the whole integral image. Each nonpivot coefficient
recovers the corresponding coefficient of that relation. -/
theorem centeredImageCoords_independent {k : Type u} [Field k] {m : ℕ} {Y : Scheme.{u}}
    [IsIntegral Y] [IsLocallyNoetherian Y]
    (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k m)) (j : Fin (m+1))
    [Nonempty (subschemeChart i j)]
    (nd : Function.Injective (pullbackSectionTop i (twistingSheaf (polyGrading k m) 1)))
    (c : Fin m → k) :
    letI := (projectionChartCoefficients (i ≫ projToSpecCoeff k m) (subschemeChart i j)).hom.toAlgebra
    LinearIndependent k (centeredImageCoords i j c) := by
  classical
  let R : Type u := Γ(Y,subschemeChart i j)
  letI : Algebra k R := (projectionChartCoefficients (i ≫ projToSpecCoeff k m) _).hom.toAlgebra
  apply Fintype.linearIndependent_iff.mpr
  intro r relation a
  let v (l : Fin (m+1)) : polyGrading k m 1 := ⟨MvPolynomial.X l,X_mem_one k m l⟩
  let F : polyGrading k m 1 := ∑ l : Fin m, r l • (v (j.succAbove l) - c l • v j)
  have eqF : F.val = ∑ l : Fin m, MvPolynomial.C (r l) *
        (MvPolynomial.X (j.succAbove l) - MvPolynomial.C (c l) * MvPolynomial.X j) := by
    simp [F,v,Algebra.smul_def,MvPolynomial.algebraMap_eq]
  have dc (b : k) : dehomCoeff k j (MvPolynomial.C b) = MvPolynomial.C b := by
    rw [dehomCoeff_eq_aeval,MvPolynomial.aeval_C,MvPolynomial.algebraMap_eq]
  have van : chartPresentation i j (dehomCoeff k j F.val) = 0 := by
    let f : MvPolynomial (Fin (m+1)) k →+* R := (chartPresentation i j).comp (dehomCoeff k j)
    have fc (t : k) : f (MvPolynomial.C t) = algebraMap k R t :=
      (congrArg (chartPresentation i j) (dc t)).trans (centeredPresentation_C i j t)
    have fx (l : Fin m) : f (MvPolynomial.X (j.succAbove l)) = chartPresentation i j (MvPolynomial.X l) :=
      congrArg (chartPresentation i j) (dehomCoeff_X_succAbove k j l)
    have fj : f (MvPolynomial.X j) = 1 :=
      (congrArg (chartPresentation i j) (dehomCoeff_X_self k j)).trans (map_one (chartPresentation i j))
    let term (l : Fin m) := MvPolynomial.C (r l) *
      (MvPolynomial.X (j.succAbove l) - MvPolynomial.C (c l) * MvPolynomial.X j)
    have each (l : Fin m) : f (term l) = r l • centeredImageCoords i j c l := by
      change f (MvPolynomial.C (r l) * (MvPolynomial.X (j.succAbove l) -
          MvPolynomial.C (c l) * MvPolynomial.X j)) = _
      rw [f.map_mul, f.map_sub, f.map_mul, fc, fc, fx, fj, mul_one, Algebra.smul_def] <;> rfl
    change f F.val = 0
    exact image_sum_zero (P := MvPolynomial (Fin (m+1)) k) (R := R) f F.val term
      (fun l : Fin m => r l • centeredImageCoords i j c l) eqF each relation
  have Fzero : F = 0 := imageForm_zero_of_chart i j nd F van
  have formZero : F.val = 0 := congrArg (fun x : polyGrading k m 1 => x.val) Fzero
  exact centered_polynomial_recovers_coefficient j c r (eqF.symm.trans formZero) a

private theorem chartPointConstants {k : Type u} [Field k] {Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) (U : Y.Opens) (y : Spec (.of k) ⟶ Y) (overk : y ≫ p = 𝟙 _)
    (inside : ⊤ ≤ y ⁻¹ᵁ U) :
    projectionChartCoefficients p U ≫ y.appLE U ⊤ inside ≫ (Scheme.ΓSpecIso (.of k)).hom =
      𝟙 (CommRingCat.of k) := by
  have f : p.appTop ≫ Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op = p.appLE ⊤ U le_top := by
    rw [← appLE_top_top_eq_appTop p (by simp)]
    exact p.appLE_map _ _
  have h : p.appLE ⊤ U le_top ≫ y.appLE U ⊤ inside = (y ≫ p).appLE ⊤ ⊤ (by simp) :=
    Scheme.Hom.appLE_comp_appLE y p _ _ _ _ _
  calc
    _ = (Scheme.ΓSpecIso (.of k)).inv ≫ (p.appLE ⊤ U le_top ≫ y.appLE U ⊤ inside) ≫
        (Scheme.ΓSpecIso (.of k)).hom := by simp only [projectionChartCoefficients,← f,Category.assoc]
    _ = 𝟙 _ := by rw [h,overk,appLE_top_top_eq_appTop]; simp

private theorem chart_retraction_sub {K R : CommRingCat.{u}} (β : K ⟶ R) (e : R ⟶ K)
    (retract : β ≫ e = 𝟙 K) (t : R) : e.hom (t - β.hom (e.hom t)) = 0 := by
  have h : e.hom (β.hom (e.hom t)) = e.hom t := ConcreteCategory.congr_hom retract (e.hom t)
  exact (e.hom.map_sub t (β.hom (e.hom t))).trans (sub_eq_zero.mpr h.symm)

set_option maxHeartbeats 650000 in
/-- Centering at the actual rational-point values makes each translated
coordinate zero under that point's ring map. -/
theorem centeredImageCoords_atPoint {k : Type u} [Field k] {m : ℕ} {Y : Scheme.{u}}
    (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k m)) (y : Spec (.of k) ⟶ Y)
    (overk : y ≫ i ≫ projToSpecCoeff k m = 𝟙 _) (j : Fin (m+1))
    (inside : ⊤ ≤ y ⁻¹ᵁ subschemeChart i j) (a : Fin m) :
    (y.appLE (subschemeChart i j) ⊤ inside ≫ (Scheme.ΓSpecIso (.of k)).hom).hom
      (centeredImageCoords i j (imageCoordinateValues i j y inside) a) = 0 := by
  unfold centeredImageCoords imageCoordinateValues
  exact chart_retraction_sub (K := CommRingCat.of k) (R := Γ(Y,subschemeChart i j))
    (projectionChartCoefficients (i ≫ projToSpecCoeff k m) (subschemeChart i j))
    (y.appLE (subschemeChart i j) ⊤ inside ≫ (Scheme.ΓSpecIso (CommRingCat.of k)).hom)
    (chartPointConstants (i ≫ projToSpecCoeff k m) (subschemeChart i j) y overk inside)
    (chartPresentation i j (MvPolynomial.X a))

set_option maxHeartbeats 650000 in
/-- On a chart containing the supplied original-field point the centered
coordinates vanish there, generate the actual affine ring, and are linearly
independent over the ground field. -/
theorem rationalPoint_centeredChartCoordinates {k : Type u} [Field k] {m : ℕ} {Y : Scheme.{u}}
    [IsIntegral Y] (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k m)) [IsClosedImmersion i]
    (nd : Function.Injective (pullbackSectionTop i (twistingSheaf (polyGrading k m) 1)))
    (y : Spec (.of k) ⟶ Y) (overk : y ≫ i ≫ projToSpecCoeff k m = 𝟙 _)
    (j : Fin (m+1)) (inside : ⊤ ≤ y ⁻¹ᵁ subschemeChart i j) :
    let U := subschemeChart i j
    let x := centeredImageCoords i j (imageCoordinateValues i j y inside)
    letI := (projectionChartCoefficients (i ≫ projToSpecCoeff k m) U).hom.toAlgebra
    (∀ a, (y.appLE U ⊤ inside ≫ (Scheme.ΓSpecIso (.of k)).hom).hom (x a) = 0) ∧
      Algebra.adjoin k (Set.range x) = ⊤ ∧ LinearIndependent k x := by
  let P := AlgebraicGeometry.Proj (polyGrading k m)
  letI : IsProper (projToSpecCoeff k m) := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k m
  letI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian (projToSpecCoeff k m)
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian i
  let U := subschemeChart i j
  letI : Nonempty U :=
    ⟨⟨y (genericPoint (Spec (.of k))),inside (show genericPoint (Spec (.of k)) ∈ ⊤ from trivial)⟩⟩
  let c := imageCoordinateValues i j y inside
  exact ⟨centeredImageCoords_atPoint i y overk j inside,
    centeredImageCoords_generate i j c,centeredImageCoords_independent i j nd c⟩

end FanoThreefolds.PanelE
