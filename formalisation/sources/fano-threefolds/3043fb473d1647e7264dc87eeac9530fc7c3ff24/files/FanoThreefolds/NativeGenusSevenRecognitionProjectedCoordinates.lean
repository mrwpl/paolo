import FanoThreefolds.NativeGenusBoundSubsystemMap
import FanoThreefolds.NativeGenusBoundRatioEquiv
import FanoThreefolds.NativeGenusBoundTangentCentre
import FanoThreefolds.NativeGenusSevenRecognitionJetCalculus
import FanoThreefolds.NativeGenusSevenRecognitionImageEquation
import FanoThreefolds.NativeGenusSevenRecognitionFormsEquiv
import FanoThreefolds.NativeGenusBoundImageDegree
import FanoThreefolds.PanelEResidualSmallAmpleHyperplaneCharts
import FanoThreefolds.PanelGRegularCutTarget

section CommonRatio

/-! Comparison on the intersection of two pivot opens. Both sets of
coordinates are read from the same global sections on the source. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace Module Opposite
open Stacks.ProjectiveFromSections (resT)
open Stacks.ProjectiveChart (subschemeChart)
open Stacks.NonvanishingOpen (nonvanishingOpen)
open Stacks.AlgebraicGeometry.GeneratingSectionsRestrict (nonvanishingOpen_pullbackGlobalSections)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open FanoThreefolds.PanelE.PointProjAtlas (coordRatio openCoeffHom)
open FanoThreefolds.PanelG.RegularCut (cutTwist)

universe u v
namespace FanoThreefolds.PanelE.GenusSevenRecognition
open GenusBound.GenericLine GenusBound.Ratio LowGenus

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
attribute [local instance] PanelG.RegularCut.cutTwistInvertible PanelG.RegularCut.cutBaseInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
variable {k : Type u} [Field k] {X Y Z : Scheme.{u}} {n m : ℕ}

private theorem system_generic (f : X ⟶ Y) [IsIntegral X] [IsIntegral Y] [IsDominant f] :
    f (genericPoint X) = genericPoint Y :=
  ((tfae_isDominant_of_isIntegral f).out 1 2).mp (inferInstance : IsDominant f)

private theorem injective_on_system_open (f : X ⟶ Y) [IsIntegral X] [IsIntegral Y]
    [IsDominant f] {U : Y.Opens} {V : X.Opens} (le : V ≤ f ⁻¹ᵁ U)
    (mem : genericPoint X ∈ V) : Function.Injective (f.appLE U V le).hom := by
  have hit : f (genericPoint X) ∈ U := le mem
  have inj : Function.Injective (Y.presheaf.germ U (f (genericPoint X)) hit).hom :=
    germ_injective_of_isIntegral Y _ hit
  have hfield : IsField (Y.presheaf.stalk (f (genericPoint X))) := by
    rw [system_generic f]
    exact Field.toIsField Y.functionField
  letI : Field (Y.presheaf.stalk (f (genericPoint X))) := hfield.toField
  have square : f.appLE U V le ≫ X.presheaf.germ V (genericPoint X) mem =
      Y.presheaf.germ U (f (genericPoint X)) hit ≫ f.stalkMap (genericPoint X) := by
    rw [Scheme.Hom.germ_stalkMap,Scheme.Hom.appLE,Category.assoc,X.presheaf.germ_res]
  have ev (c : Γ(Y,U)) :
      (X.presheaf.germ V (genericPoint X) mem).hom ((f.appLE U V le).hom c) =
      (f.stalkMap (genericPoint X)).hom ((Y.presheaf.germ U (f (genericPoint X)) hit).hom c) := by
    simpa using congrArg (fun φ => (CommRingCat.Hom.hom φ) c) square
  intro a b hab
  exact inj ((f.stalkMap (genericPoint X)).hom.injective (by rw [← ev,← ev,hab]))

private theorem change_frame {H M : Y.Modules} (e : H ⟶ M) (U : Y.Opens) (x y : Γ(H,⊤))
    (c : Γ(Y,U)) (rel : resT U x = c • resT U y) :
    resT U (e.app ⊤ x) = c • resT U (e.app ⊤ y) := by
  have nat (v : Γ(H,⊤)) : e.app U (resT U v) = resT U (e.app ⊤ v) :=
    PresheafOfModules.naturality_apply e.val (homOfLE (le_top : U ≤ ⊤)).op v
  exact (nat x).symm.trans ((congrArg (fun w : Γ(H,U) => e.app U w) rel).trans
    ((Scheme.Modules.Hom.app_smul e c (resT U y)).trans
      (congrArg (fun w : Γ(M,U) => c • w) (nat y))))

private theorem pull_ratio (π : X ⟶ Y) (H : Y.Modules) (U : Y.Opens) (W : X.Opens)
    (le : W ≤ π ⁻¹ᵁ U) (x y : Γ(H,⊤)) (c : Γ(Y,U)) (rel : resT U x = c • resT U y) :
    resT W (pullbackGlobalSections π H x) =
      (π.appLE U W le).hom c • resT W (pullbackGlobalSections π H y) := by
  have restrict (t : Γ(H,⊤)) :
      resT W (pullbackGlobalSections π H t) = pullbackSectionHom π H U W le (resT U t) := by
    rw [Stacks.PullbackUnitComparisonSection.pullbackGlobalSections_eq_pullbackSectionHom π H (by simp)]
    exact (Stacks.AlgebraicGeometry.ProjChartCocycleMatch.resTop_pullbackSectionHom π H ⊤
      (by simp) (by simp) (le_top : W ≤ ⊤) t).trans
        (pullbackSectionHom_map π H ⊤ U le_top W le (by simp) t).symm
  rw [restrict,restrict,rel]
  exact pullbackSectionHom_smul π H U W le c (resT U y)

private theorem frame_open {H M : Y.Modules} [Stacks.Ample.IsInvertibleModule Y H]
    [Stacks.Ample.IsInvertibleModule Y M] (e : H ≅ M) (x : Γ(H,⊤)) :
    nonvanishingOpen Y M (e.hom.app ⊤ x) = nonvanishingOpen Y H x :=
  Opens.ext (Stacks.Ample.nonvanishingLocus_congr e x)

private theorem chart_factor (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k n))
    (a : Fin (n+1)) (H : Y.Modules) (e : cutTwist j 1 ≅ H) (L : polyGrading k n 1) :
    let U := subschemeChart j a
    resT U (e.hom.app ⊤ (restrictForms j 1 L)) =
      normalized j a L.val • resT U (e.hom.app ⊤ (smallAmplePivotSection j a)) := by
  intro U
  let P : (AlgebraicGeometry.Proj (polyGrading k n)).Modules := twistingSheaf (polyGrading k n) 1
  let t := degreeSection (polyGrading k n) 1 L
  apply change_frame e.hom
  exact (congrArg (fun x : Γ(cutTwist j 1,⊤) => resT U x)
    (pullbackGlobalSections_eq_pullbackSectionTop j P t).symm).trans
      (imageLinearForm_on_standardChart j a L)

private theorem chart_pivot (z : Z ⟶ AlgebraicGeometry.Proj (polyGrading k m))
    (i l : Fin (m+1)) :
    let U := subschemeChart z i
    resT U (smallAmplePivotSection z l) = coordRatio z i l • resT U (smallAmplePivotSection z i) :=
  imageLinearForm_on_standardChart z i ⟨MvPolynomial.X l,MvPolynomial.isHomogeneous_X k l⟩

private theorem coeff (π : X ⟶ Y) (s : Y ⟶ Spec (.of k)) (q : X ⟶ Spec (.of k))
    (tri : π ≫ s = q) (U : Y.Opens) (W : X.Opens) (le : W ≤ π ⁻¹ᵁ U) (c : k) :
    (π.appLE U W le).hom ((openCoeffHom s U).hom c) = (openCoeffHom q W).hom c := by
  subst q
  have eq : s.appLE ⊤ U le_top ≫ π.appLE U W le = (π ≫ s).appLE ⊤ W le_top :=
    Scheme.Hom.appLE_comp_appLE π s ⊤ U W le_top le
  exact ConcreteCategory.congr_hom eq ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)

variable (π : X ⟶ Y) (g : X ⟶ Z) (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k n))
    (z : Z ⟶ AlgebraicGeometry.Proj (polyGrading k m))
    (H : Y.Modules) [Stacks.Ample.IsInvertibleModule Y H] (e : cutTwist j 1 ≅ H)
    (p : (Scheme.Modules.pullback g).obj (cutTwist z 1) ⟶ (Scheme.Modules.pullback π).obj H)
    (a : Fin (n+1)) (i : Fin (m+1))

private theorem cross_mult (L M : polyGrading k n 1) (l : Fin (m+1))
    (eqL : p.app ⊤ (pullbackGlobalSections g (cutTwist z 1) (smallAmplePivotSection z i)) =
      pullbackGlobalSections π H (e.hom.app ⊤ (restrictForms j 1 L)))
    (eqM : p.app ⊤ (pullbackGlobalSections g (cutTwist z 1) (smallAmplePivotSection z l)) =
      pullbackGlobalSections π H (e.hom.app ⊤ (restrictForms j 1 M)))
    (W : X.Opens) (hW : W ≤ π ⁻¹ᵁ subschemeChart j a) (hV : W ≤ g ⁻¹ᵁ subschemeChart z i) :
    (g.appLE (subschemeChart z i) W hV).hom (coordRatio z i l) *
        (π.appLE (subschemeChart j a) W hW).hom (normalized j a L.val) =
      (π.appLE (subschemeChart j a) W hW).hom (normalized j a M.val) := by
  let t := e.hom.app ⊤ (smallAmplePivotSection j a)
  let F := (Scheme.Modules.pullback π).obj H
  letI : Stacks.Ample.IsInvertibleModule X F := isInvertible_pullbackObj _ _
  have good : W ≤ nonvanishingOpen X F (pullbackGlobalSections π H t) := by
    dsimp only [t]
    rw [nonvanishingOpen_pullbackGlobalSections,frame_open e (smallAmplePivotSection j a),
      ← smallAmplePivot_open]
    exact hW
  let vs (N : polyGrading k n 1) := e.hom.app ⊤ (restrictForms j 1 N)
  have first (N : polyGrading k n 1) :
      resT W (pullbackGlobalSections π H (vs N)) =
        (π.appLE (subschemeChart j a) W hW).hom (normalized j a N.val) • resT W (pullbackGlobalSections π H t) :=
    pull_ratio π H _ W hW (vs N) t _ (chart_factor j a H e N)
  have second := change_frame p W _ _ _ (pull_ratio g (cutTwist z 1) _ W hV
    (smallAmplePivotSection z l) (smallAmplePivotSection z i) _ (chart_pivot z i l))
  rw [eqL,eqM] at second
  apply (Stacks.NonvanishingSpelling.bijective_smul X F (pullbackGlobalSections π H t) good).1
  change ((g.appLE (subschemeChart z i) W hV).hom (coordRatio z i l) *
    (π.appLE (subschemeChart j a) W hW).hom (normalized j a L.val)) •
      resT W (pullbackGlobalSections π H t) =
    (π.appLE (subschemeChart j a) W hW).hom (normalized j a M.val) •
      resT W (pullbackGlobalSections π H t)
  rw [mul_smul,← first L,← first M]
  exact second.symm

variable [IsIntegral X] [IsIntegral Y] [IsIntegral Z] [IsDominant π] [IsDominant g]
    [IsClosedImmersion z]

set_option maxHeartbeats 500000 in
theorem residual_equations (s : Y ⟶ Spec (.of k)) (complete : CompletePolarization s j)
    (tri : g ≫ z ≫ projToSpecCoeff k m = π ≫ s)
    (L : Fin (m+1) → polyGrading k n 1)
    (nz : normalized j a (L i).val ≠ 0)
    (gi : genericPoint Z ∈ subschemeChart z i)
    (eq : ∀ l, p.app ⊤ (pullbackGlobalSections g (cutTwist z 1) (smallAmplePivotSection z l)) =
      pullbackGlobalSections π H (e.hom.app ⊤ (restrictForms j 1 (L l)))) :
    letI := chartAlgebra j a
    ∀ d : ℕ, ∀ F : polyGrading k m (d+1),
      MvPolynomial.aeval (fun l => normalized j a (L l).val) F.val = 0 ↔
        F.val ∈ (z (genericPoint Z)).asHomogeneousIdeal := by
  letI := chartAlgebra j a
  letI := chartAlgebra z i
  letI : Nonempty (subschemeChart z i) := ⟨⟨_,gi⟩⟩
  let W := (π ⁻¹ᵁ subschemeChart j a) ⊓ (g ⁻¹ᵁ subschemeChart z i)
  have hW : W ≤ π ⁻¹ᵁ subschemeChart j a := inf_le_left
  have hV : W ≤ g ⁻¹ᵁ subschemeChart z i := inf_le_right
  have mem : genericPoint X ∈ W := by
    have left : π (genericPoint X) ∈ subschemeChart j a := by
      rw [system_generic π]
      exact chart_contains_generic j a s complete
    have right : genericPoint X ∈ g ⁻¹ᵁ subschemeChart z i := by
      change g (genericPoint X) ∈ subschemeChart z i
      rw [system_generic g]
      exact gi
    exact ⟨left,right⟩
  letI : Nonempty W := ⟨⟨_,mem⟩⟩
  letI : Algebra k Γ(X,W) := (openCoeffHom (π ≫ s) W).hom.toAlgebra
  let φ : chart j a →ₐ[k] Γ(X,W) :=
    { (π.appLE (subschemeChart j a) W hW).hom with
      commutes' := coeff π _ _ (congrArg (π ≫ ·) complete.1) _ _ hW }
  let ψ : chart z i →ₐ[k] Γ(X,W) :=
    { (g.appLE (subschemeChart z i) W hV).hom with
      commutes' := coeff g _ _ tri _ _ hV }
  have mono₁ : Function.Injective φ := injective_on_system_open π hW mem
  have mono₂ : Function.Injective ψ := injective_on_system_open g hV mem
  have notzero : φ (normalized j a (L i).val) ≠ 0 :=
    fun h => nz (mono₁ (h.trans (map_zero _).symm))
  intro d F
  have e₀ (l : Fin (m+1)) : ψ (coordRatio z i l) * φ (normalized j a (L i).val) =
      φ (normalized j a (L l).val) :=
    cross_mult π g j z H e p a i _ _ l (eq i) (eq l) W hW hV
  refine (matching_zero (z := fun l => normalized j a (L l).val) (y := coordRatio z i) φ ψ mono₁ mono₂ notzero e₀ d F.property).trans ?_
  rw [evaluate_ratios z i]
  exact normalized_zero_iff z i (d+1) F

end
end FanoThreefolds.PanelE.GenusSevenRecognition

end CommonRatio

section ImageTuple

/-! The scheme image of a subsystem, with its polarization and the
identities of individual sections on the full domain of definition. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff X_mem_one)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections (globalSectionsModule)
open Stacks.NonvanishingOpen (nonvanishingOpen)
open Stacks.ProjectiveChart (subschemeChart)
open FanoThreefolds.PanelG.RegularCut (cutTwist)

universe u
namespace FanoThreefolds.PanelE.GenusSevenRecognition
open GenusBound.Point GenusBound.GenericLine LowGenus
open PanelB.LinearSection (One)
open Stacks.ProjectiveFromSections (GeneratesStalks)
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

attribute [local instance] MvPolynomial.gradedAlgebra globalSectionsModule recognitionDivisorInvertible
attribute [local instance] PanelG.RegularCut.cutTwistInvertible PanelG.RegularCut.cutBaseInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
variable {k : Type u} [Field k] {X Y Z : Scheme.{u}} {m : ℕ}

private theorem factor_tuple {P : Scheme.{u}} {ι : Type}
    (g : X ⟶ Z) (z : Z ⟶ P) (j : X ⟶ P) (fac : g ≫ z = j)
    (L : P.Modules) (t : ι → Γ(L,⊤)) (M : X.Modules) (v : ι → Γ(M,⊤))
    (h : ∃ e : (Scheme.Modules.pullback j).obj L ≅ M,
      ∀ i, e.hom.app ⊤ (pullbackGlobalSections j L (t i)) = v i) :
    ∃ a : (Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback z).obj L) ≅ M,
      ∀ i, a.hom.app ⊤ (pullbackGlobalSections g ((Scheme.Modules.pullback z).obj L)
        (pullbackGlobalSections z L (t i))) = v i := by
  rw [← fac] at h
  obtain ⟨e,he⟩ := h
  let c := (Scheme.Modules.pullbackComp g z).app L
  refine ⟨c ≪≫ e,fun i => ?_⟩
  have eq : c.hom.app ⊤ (pullbackGlobalSections g ((Scheme.Modules.pullback z).obj L)
      (pullbackGlobalSections z L (t i))) = pullbackGlobalSections (g ≫ z) L (t i) :=
    ConcreteCategory.congr_hom (pullbackGlobalSections_comp_hom g z L) (t i)
  exact (congrArg (fun x : Γ((Scheme.Modules.pullback (g ≫ z)).obj L,⊤) =>
    e.hom.app ⊤ x) eq).trans (he i)

/-- The same sections on a factorization through a closed image. -/
private theorem factor_coordinates (g : X ⟶ Z)
    (z : Z ⟶ AlgebraicGeometry.Proj (polyGrading k m))
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k m)) (fac : g ≫ z = j)
    (M : X.Modules) (v : Fin (m+1) → Γ(M,⊤)) (e : cutTwist j 1 ≅ M)
    (he : ∀ i, e.hom.app ⊤ (smallAmplePivotSection j i) = v i) :
    ∃ a : (Scheme.Modules.pullback g).obj (cutTwist z 1) ≅ M,
      ∀ i, a.hom.app ⊤ (pullbackGlobalSections g (cutTwist z 1) (smallAmplePivotSection z i)) =
        v i := by
  let P := AlgebraicGeometry.Proj (polyGrading k m)
  let L : P.Modules := twistingSheaf (polyGrading k m) 1
  let t : Fin (m+1) → Γ(L,⊤) := fun i =>
    degreeSection (polyGrading k m) 1 ⟨MvPolynomial.X i,X_mem_one k m i⟩
  exact factor_tuple g z j fac L t M v ⟨e,he⟩


private theorem image_tuple (s : X ⟶ Spec (.of k)) (M : X.Modules)
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 4)) (cj : CompletePolarization s j)
    (pol : cutTwist j 1 ≅ M)
    (g : X ⟶ Z) (z : Z ⟶ AlgebraicGeometry.Proj (polyGrading k 4))
    (fac : g ≫ z = j) :
    ∃ v : Fin 5 → globalSectionsOverField k s M, LinearIndependent k v ∧
      ∃ a : (Scheme.Modules.pullback g).obj (cutTwist z 1) ≅ M,
        ∀ i, a.hom.app ⊤ (pullbackGlobalSections g (cutTwist z 1) (smallAmplePivotSection z i)) =
          v i := by
  obtain ⟨E,hE⟩ := forms_equiv s j cj M pol
  let b : Fin 5 → One k 4 := fun i => ⟨MvPolynomial.X i,X_mem_one k 4 i⟩
  have ind : LinearIndependent k b := by
    apply LinearIndependent.of_comp (polyGrading k 4 1).subtype
    exact MvPolynomial.linearIndependent_X (Fin 5) k
  let v := E.symm.toLinearMap ∘ b
  refine ⟨v,ind.map' _ (LinearMap.ker_eq_bot.mpr E.symm.injective),?_⟩
  apply factor_coordinates g z j fac M v pol
  intro i
  have eq : smallAmplePivotSection j i = restrictForms j 1 (b i) :=
    pullbackGlobalSections_eq_pullbackSectionTop j
      (twistingSheaf (polyGrading k 4) 1) (degreeSection (polyGrading k 4) 1 (b i))
  have e := hE (v i)
  rw [show E (v i) = b i from E.apply_symm_apply _] at e
  rw [eq]
  exact e

set_option maxHeartbeats 450000 in
theorem image_coordinates [IsIntegral X] (s : X ⟶ Spec (.of k)) [IsProper s]
    (dx : topologicalKrullDim X = 3) (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M]
    (can : M ≅ sheafDual (canonicalBundle s))
    (count : Module.finrank k (globalSectionsOverField k s M) = 5)
    (gen : GeneratesStalks (id : Γ(M,⊤) → Γ(M,⊤)))
    (vol : selfIntersectionNumber k s (𝟙 X) 3 dx.le M = 4) :
    ∃ (T : Scheme.{u}) (z : T ⟶ AlgebraicGeometry.Proj (polyGrading k 4))
      (g : X ⟶ T) (it : IsIntegral T),
      letI := it
      IsClosedImmersion z ∧ IsDominant g ∧ g ≫ z ≫ projToSpecCoeff k 4 = s ∧
      genericPoint T ∈ subschemeChart z 0 ∧
      ((∀ Q : polyGrading k 4 2, Q.val ∈ (z (genericPoint T)).asHomogeneousIdeal → Q.val = 0) →
        ∀ F : polyGrading k 4 3, F.val ∈ (z (genericPoint T)).asHomogeneousIdeal → F.val = 0) ∧
      ∃ v : Fin 5 → globalSectionsOverField k s M, LinearIndependent k v ∧
      ∃ a : (Scheme.Modules.pullback g).obj (cutTwist z 1) ≅ M,
        ∀ i, a.hom.app ⊤ (pullbackGlobalSections g (cutTwist z 1)
          (smallAmplePivotSection z i)) = v i := by
  obtain ⟨j,hj,tri,⟨pol⟩,full⟩ := generated_map s M 4 count gen
  letI : IsIntegral j.image := Stacks.Chow.isIntegral_image j
  letI ht : IsProper j.toImage := Stacks.Chow.isProper_toImage j
  letI : LocallyOfFiniteType j.toImage := ht.toLocallyOfFiniteType
  letI : IsClosedImmersion j.imageι := IsClosedImmersion.instSubschemeι _
  obtain ⟨dy,product⟩ := map_degree s dx M vol (by norm_num) j tri pol
  have cj : CompletePolarization s j := ⟨tri,⟨pol ≪≫ can⟩,full⟩
  have overBase : j.toImage ≫ j.imageι ≫ projToSpecCoeff k 4 = s := by
    rw [← Category.assoc,j.toImage_imageι,tri]
  refine ⟨j.image,j.imageι,j.toImage,inferInstance,
    inferInstanceAs (IsClosedImmersion j.ker.subschemeι),inferInstanceAs (IsDominant j.toImage),overBase,
    ?_,cubic_clear j.imageι dy (degreeOver j.toImage) product,
    image_tuple s M j cj pol _ _ j.toImage_imageι⟩
  have η : j.toImage (genericPoint X) = genericPoint j.image :=
    ((tfae_isDominant_of_isIntegral j.toImage).out 1 2).mp (inferInstance : IsDominant j.toImage)
  rw [← η]
  change genericPoint X ∈ subschemeChart (j.toImage ≫ j.imageι) 0
  rw [j.toImage_imageι]
  exact chart_contains_generic j 0 s cj

end
end FanoThreefolds.PanelE.GenusSevenRecognition

end ImageTuple

section ProjectedCubics

open AlgebraicGeometry CategoryTheory TopologicalSpace Module
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.ProjectiveChart (subschemeChart)
open Stacks.ProjectiveFromSections (GeneratesStalks)
open FanoThreefolds.PanelG.RegularCut (cutTwist)
open FanoThreefolds.PanelB.LinearSection (One)

universe u
namespace FanoThreefolds.PanelE.GenusSevenRecognition
open LowGenus GenusBound.GenericLine
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
attribute [local instance] PanelG.RegularCut.cutTwistInvertible PanelG.RegularCut.cutBaseInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Y : Scheme.{u}}

set_option maxHeartbeats 520000 in
theorem projected_cubics [IsIntegral X] [IsIntegral Y]
    (s : Y ⟶ Spec (.of k)) (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 8))
    (complete : CompletePolarization s j) (a : Fin 9) [Nonempty (subschemeChart j a)]
    (π : X ⟶ Y) [IsDominant π] [IsProper (π ≫ s)]
    (dx : topologicalKrullDim X = 3) (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M]
    (can : M ≅ sheafDual (canonicalBundle (π ≫ s)))
    (count : finrank k (globalSectionsOverField k (π ≫ s) M) = 5)
    (gen : GeneratesStalks (id : Γ(M,⊤) → Γ(M,⊤)))
    (vol : selfIntersectionNumber k (π ≫ s) (𝟙 X) 3 dx.le M = 4)
    (τ : M ⟶ (Scheme.Modules.pullback π).obj (cutTwist j 1))
    (B : globalSectionsOverField k (π ≫ s) M →ₗ[k] One k 8)
    (acts : ∀ v, τ.app ⊤ v = pullbackGlobalSections π (cutTwist j 1) (restrictForms j 1 (B v))) :
    letI := chartAlgebra j a
    ∀ (L : One k 8 →ₗ[k] chart j a), (∀ x, L x = normalized j a x.val) →
      Function.Injective (L.comp B) →
      let U := LinearMap.range (L.comp B)
      15 ≤ finrank k (U * U : Submodule k (chart j a)) →
        35 ≤ finrank k (U^3 : Submodule k (chart j a)) := by
  letI := chartAlgebra j a
  intro L eval inj U low
  obtain ⟨T,z,g,it,data⟩ := image_coordinates (π ≫ s) dx M can count gen vol
  letI := it
  obtain ⟨iz,ig,tri,gi,clear,v,ind,c,hc⟩ := data
  let P := cutTwist j 1
  let y : Fin 5 → chart j a := fun i => L (B (v i))
  have lin : LinearIndependent k y := ind.map' (L.comp B) (LinearMap.ker_eq_bot.mpr inj)
  have span : Submodule.span k (Set.range y) = U := by
    letI : FiniteDimensional k (globalSectionsOverField k (π ≫ s) M) :=
      Module.finite_of_finrank_pos (by rw [count]; decide)
    letI : FiniteDimensional k U := by unfold U; infer_instance
    refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨i,rfl⟩
      exact ⟨v i,rfl⟩
    · unfold U
      rw [LinearMap.finrank_range_of_inj inj,count,finrank_span_eq_card lin,Fintype.card_fin]
  have nz : normalized j a (B (v 0)).val ≠ 0 := by
    rw [← eval]
    exact lin.ne_zero 0
  let β := c.hom ≫ τ
  have eq (l : Fin 5) : β.app ⊤ (pullbackGlobalSections g (cutTwist z 1)
      (smallAmplePivotSection z l)) = pullbackGlobalSections π P (restrictForms j 1 (B (v l))) := by
    change τ.app ⊤ (c.hom.app ⊤ _) = _
    rw [hc]
    exact acts _
  have rel := residual_equations π g j z P (Iso.refl _) β a 0 s complete tri
    (fun i => B (v i)) nz gi eq
  have yy : (fun i => normalized j a (B (v i)).val) = y := funext fun i => (eval _).symm
  rw [yy] at rel
  have quad : NoRelation k y 2 := by
    apply (no_relation_iff span 2).mpr
    rw [pow_two]
    refine le_trans ?_ low
    rw [MvPolynomial.finrank_homogeneousSubmodule,Fintype.card_fin]
    decide
  have cubic : NoRelation k y 3 := by
    intro F van
    exact clear (fun G mem => quad G ((rel 1 G).mpr mem)) F ((rel 2 F).mp van)
  have h := (no_relation_iff span 3).mp cubic
  refine le_trans ?_ h
  rw [MvPolynomial.finrank_homogeneousSubmodule,Fintype.card_fin]
  decide

end FanoThreefolds.PanelE.GenusSevenRecognition

end ProjectedCubics
