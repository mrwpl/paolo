import FanoThreefolds.NativeGenusSixConstructionOrdinaryDivisor
import FanoThreefolds.PanelGRegularCutProof

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open FanoThreefolds.PanelB FanoThreefolds.PanelG.RegularCut
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u

namespace FanoThreefolds.PanelE.GenusSix.Ordinary

@[instance_reducible] private noncomputable local instance quadricTensor (Z : Scheme.{u}) :
    MonoidalCategory Z.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal Z.sheaf.obj Z.ringCatSheaf.2

attribute [local instance] MvPolynomial.gradedAlgebra cutBaseInvertible cutTwistInvertible
  recognitionDivisorInvertible

variable {k : Type u} [Field k]

/-- The conormal line is O(-2), so adjunction on the fourfold with
canonical bundle O(-3) gives O(-1) on the actual quadric section. -/
private theorem quadric_adjunction {P : Scheme.{u}} (i : P ⟶ AlgebraicGeometry.Proj (polyGrading k 9))
    (p : P ⟶ Spec (.of k)) (z : (cutTwist i 2).sections) (reg : IsRegularSection _ _ z)
    (D : P.IdealSheafData) (cut : zeroScheme P (cutTwist i 2) (z.eval (op ⊤)) = D)
    [SmoothOfRelativeDimension 4 p] [SmoothOfRelativeDimension 3 (D.subschemeι ≫ p)]
    (up : relativeTop p 4 ≅ cutTwist i (-3)) :
    Nonempty (canonicalBundle (D.subschemeι ≫ p) ≅ cutTwist (D.subschemeι ≫ i) (-1)) := by
  subst D
  let b := (zeroScheme P (cutTwist i 2) (z.eval (op ⊤))).subschemeι
  let W := relativeTop (b ≫ p) 3
  let T := cutTwist (b ≫ i)
  let pb (n : ℤ) := (Scheme.Modules.pullbackComp b i).app (twistingSheaf (polyGrading k 9) n)
  let adj := (cartierCanonical p 3 (cutTwist i 2) (cutTwist i (-2)) z reg
    (cutTwistProduct i (-2) 2 0 (by decide) ≪≫ cutTwistUnit i)).some
  let f : T (-3) ≅ T (-2) ⊗ W :=
    (pb (-3)).symm ≪≫ (Scheme.Modules.pullback b).mapIso up.symm ≪≫
      adj ≪≫ whiskerRightIso (pb (-2)) W
  let ev := cutTwistProduct (b ≫ i) 2 (-2) 0 (by decide) ≪≫ cutTwistUnit (b ≫ i)
  exact ⟨(λ_ W).symm ≪≫ whiskerRightIso ev.symm W ≪≫ α_ (T 2) (T (-2)) W ≪≫
    whiskerLeftIso (T 2) f.symm ≪≫ cutTwistProduct (b ≫ i) 2 (-3) (-1) (by decide)⟩

/-- Smoothness of the original section and connectedness of its divisor
presentation imply integrality. Transport the top differential forms along
the same isomorphism of schemes over the ground field. -/
theorem quadric_geometry [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    (v : X ⟶ AlgebraicGeometry.Proj (polyGrading k 9)) [IsClosedImmersion v]
    [Smooth (v ≫ projToSpecCoeff k 9)] (c : Fin 3 × Fin 10 → k) (good : IsSmoothExpectedSection k c)
    (Q : polyGrading k 9 2) (e : X ≅ (quadricDivisor c Q).subscheme)
    (triangle : e.hom ≫ divisorEmbedding c Q = v) (dim : topologicalKrullDim X = 3) :
    IsIntegral X ∧ Nonempty (canonicalBundle (v ≫ projToSpecCoeff k 9) ≅ cutTwist v (-1)) := by
  let D := quadricDivisor c Q
  let i := (prefixIdeal c 2).subschemeι
  let p := prefixStructure c 2
  let s := v ≫ projToSpecCoeff k 9
  let t := D.subschemeι ≫ p
  have dimD : topologicalKrullDim D.subscheme = 3 :=
    (IsHomeomorph.topologicalKrullDim_eq _ (Scheme.homeoOfIso e).isHomeomorph).symm.trans dim
  letI : ConnectedSpace X := (Scheme.homeoOfIso e).connectedSpace_iff.mpr (quadric_connected c good Q dimD)
  letI : IsIntegral X := Stacks.Chow.isIntegral_of_connectedSpace_of_smooth s
  letI : MMP.Mori.IsVariety k s := (section_projectiveVariety v).toIsVariety
  letI : SmoothOfRelativeDimension 3 s := MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 dim
  letI : SmoothOfRelativeDimension 4 p := prefixNet_smoothOfRelativeDimension c good 2
  have base : e.hom ≫ t = s := by
    change e.hom ≫ D.subschemeι ≫ i ≫ projToSpecCoeff k 9 = v ≫ projToSpecCoeff k 9
    simpa only [divisorEmbedding, Category.assoc] using congrArg (· ≫ projToSpecCoeff k 9) triangle
  have back : e.inv ≫ s = t := by rw [← base, e.inv_hom_id_assoc]
  letI : SmoothOfRelativeDimension 3 t := (congrArg (SmoothOfRelativeDimension 3) back).mp
    (inferInstance : SmoothOfRelativeDimension (0+3) (e.inv ≫ s))
  obtain ⟨cut⟩ := quadric_adjunction i p (cutSection i ⟨2,Q⟩) (quadric_regular c good Q dimD)
    D rfl (prefixCanonical_iso c good 2).some
  have square : e.hom ≫ t = s ≫ 𝟙 _ := by rw [Category.comp_id, base]
  let g := Scheme.Hom.relativeDifferentialFormsMap e.hom t s (𝟙 _) square 3
  letI : IsIso g := Scheme.Hom.isIso_relativeDifferentialFormsMap_of_etale e.hom t s (𝟙 _) square 3
  exact ⟨inferInstance,⟨(asIso g).symm ≪≫ (Scheme.Modules.pullback e.hom).mapIso cut ≪≫
    (Scheme.Modules.pullbackComp e.hom (divisorEmbedding c Q)).app _ ≪≫
      (Scheme.Modules.pullbackCongr triangle).app _⟩⟩

end FanoThreefolds.PanelE.GenusSix.Ordinary
