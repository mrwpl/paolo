import FanoThreefolds.NativeGenusNineExistenceCoefficients
import FanoThreefolds.ClaudeGenusEightExistenceUnit04
import StacksFrontier.AlgebraicGeometry.ProjCoherentCohomologyFinite.Basic

open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.ProjectiveCohomology (projModelMap projModelTwistTransport fromULiftInt)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)

universe u
namespace FanoThreefolds.PanelE.GenusNine.Existence
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

def ringAmbientMap (R : Type u) [CommRing R] :
    AlgebraicGeometry.Proj (polyGrading R 13) ⟶ projectiveSpaceAtUniverse.{u} orderedDimension :=
  projModelMap 13 (fromULiftInt R) ≫ primitiveEmbedding (ULift.{u} ℤ)

def ringAmbient (R : Type u) [CommRing R] :
    (AlgebraicGeometry.Proj (polyGrading R 13)).IdealSheafData :=
  (Grassmannian.pluckerMap.{u} 3 6).ker.comap (ringAmbientMap R)

theorem ringAmbient_field (k : Type u) [Field k] : ringAmbient k = lagrangianIdeal k := by
  let t : projectiveSpaceAtUniverse.{u} 13 ⟶ projectiveSpaceAtUniverse.{u} orderedDimension :=
    primitiveEmbedding (ULift.{u} ℤ)
  let p := (Stacks.AlgebraicGeometry.ProjBaseChange.polynomialComparison k 13).iso.inv
  let q := projectiveSpaceOver.toIntegralAtUniverse 13 (Spec (.of k))
  have overField : p ≫ q = projModelMap 13 (fromULiftInt k) :=
    (congrArg (· ≫ q) (Stacks.ProjectiveCohomology.polynomialComparison_iso_inv k 13)).trans
      (Stacks.ProjectiveCohomology.projModelIso_hom_toIntegralAtUniverse k 13)
  have compare : ringAmbientMap k = toOrderedPlucker k :=
    (congrArg (· ≫ t) overField.symm).trans (Category.assoc p q t)
  exact congrArg (fun f => (Grassmannian.pluckerMap.{u} 3 6).ker.comap f) compare

theorem ringAmbient_comap {R S : Type u} [CommRing R] [CommRing S] (h : R →+* S) :
    (ringAmbient R).comap (projModelMap 13 h) = ringAmbient S := by
  let t : projectiveSpaceAtUniverse.{u} 13 ⟶ projectiveSpaceAtUniverse.{u} orderedDimension :=
    primitiveEmbedding (ULift.{u} ℤ)
  have compare : projModelMap 13 h ≫ ringAmbientMap R = ringAmbientMap S :=
    (Category.assoc (projModelMap 13 h) (projModelMap 13 (fromULiftInt R)) t).symm.trans
      (congrArg (· ≫ t)
        (Stacks.ProjectiveCohomology.projModelMap_comp_projModelMap_fromULiftInt R S 13 h))
  let G := (Grassmannian.pluckerMap.{u} 3 6).ker
  exact (Scheme.IdealSheafData.comap_comp G (projModelMap 13 h) (ringAmbientMap R)).symm.trans
    (congrArg (fun f => G.comap f) compare)

private theorem twistLine (R : Type u) [CommRing R] :
    Stacks.Ample.IsInvertibleModule (AlgebraicGeometry.Proj (polyGrading R 13))
      (twistingSheaf (polyGrading R 13) 1) :=
  Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf _
    (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading R 13) 1
attribute [local instance] twistLine

def ringHyperplane (R : Type u) [CommRing R] (l : polyGrading R 13 1) :
    (AlgebraicGeometry.Proj (polyGrading R 13)).IdealSheafData :=
  zeroScheme _ (twistingSheaf (polyGrading R 13) 1) (degreeSection (polyGrading R 13) 1 l)

theorem ringHyperplane_comap {R S : Type u} [CommRing R] [CommRing S] (h : R →+* S)
    (a : polyGrading R 13 1) (b : polyGrading S 13 1) (eqn : MvPolynomial.map h a.val = b.val) :
    (ringHyperplane R a).comap (projModelMap 13 h) = ringHyperplane S b := by
  let f := projModelMap 13 h
  let L : (AlgebraicGeometry.Proj (polyGrading R 13)).Modules := twistingSheaf (polyGrading R 13) 1
  let M : (AlgebraicGeometry.Proj (polyGrading S 13)).Modules := twistingSheaf (polyGrading S 13) 1
  let e : (Scheme.Modules.pullback f).obj L ≅ M := projModelTwistTransport 13 h 1
  let z := degreeSection (polyGrading R 13) 1 a
  letI : Stacks.Ample.IsInvertibleModule _ ((Scheme.Modules.pullback f).obj L) :=
    isInvertible_pullbackObj f L
  have transport : e.hom.app ⊤ (pullbackGlobalSections f L z) =
      degreeSection (polyGrading S 13) 1 b := by
    refine (congrArg (fun w : Γ((Scheme.Modules.pullback f).obj L, ⊤) => e.hom.app ⊤ w)
      (pullbackGlobalSections_eq_pullbackSectionTop f L z)).trans ?_
    exact (Stacks.ProjectiveCohomology.projModelTwistTransport_app_top_degreeSection 13 h 1 a).trans
      (congrArg (degreeSection (polyGrading S 13) 1) (Subtype.ext eqn))
  exact (Stacks.Divisors.zeroScheme_pullback f L z).symm.trans
    ((Stacks.Divisors.zeroScheme_congr_iso e (pullbackGlobalSections f L z)).symm.trans
      (congrArg (fun w : Γ(M, ⊤) => zeroScheme (AlgebraicGeometry.Proj (polyGrading S 13)) M w)
        transport))

def universalForm (k : Type u) [CommRing k] (i : Fin 3) : polyGrading (Coeff k) 13 1 :=
  ⟨∑ j : Fin 14, C (X (i, j) : Coeff k) * X j,
    IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ j⟩

theorem map_universalForm (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]
    (L : Fin 3 → Form K) (i : Fin 3) :
    MvPolynomial.map (specialize k L) (universalForm k i).val = (L i).val := by
  refine Eq.trans ?_ (linear_expand (L i))
  change MvPolynomial.map (specialize k L) (∑ j : Fin 14, C (X (i, j) : Coeff k) * X j) = _
  simp [specialize, map_sum]

def familyIdeal (k : Type u) [CommRing k] :
    (AlgebraicGeometry.Proj (polyGrading (Coeff k) 13)).IdealSheafData :=
  ringAmbient (Coeff k) ⊔ ⨆ i : Fin 3, ringHyperplane (Coeff k) (universalForm k i)

abbrev project (k : Type u) [CommRing k] : (familyIdeal k).subscheme ⟶ Space k :=
  (familyIdeal k).subschemeι ≫ projToSpecCoeff (Coeff k) 13

theorem specialize_familyIdeal (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]
    (L : Fin 3 → Form K) :
    (familyIdeal k).comap (projModelMap 13 (specialize k L)) = sectionIdeal K L := by
  rw [familyIdeal, Scheme.IdealSheafData.comap_sup, ringAmbient_comap, ringAmbient_field,
    Claude20261209.GenusEight.Ring.comap_iSup, sectionIdeal]
  congr 1
  apply congrArg iSup
  funext i
  exact ringHyperplane_comap (specialize k L) _ _ (map_universalForm k L i)

theorem fibre_cartesian (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]
    (L : Fin 3 → Form K) :
    ∃ g : (sectionIdeal K L).subscheme ⟶ (familyIdeal k).subscheme,
      IsPullback g ((sectionIdeal K L).subschemeι ≫ projToSpecCoeff K 13)
        (project k) (coefficientPoint k L) := by
  obtain ⟨g, sq⟩ := Claude20261209.GenusEight.Ring.closed_square (familyIdeal k) _ _
    (specialize_familyIdeal k L)
  refine ⟨g, sq.paste_vert ?_⟩
  change IsPullback (projModelMap 13 (specialize k L)) (projToSpecCoeff K 13)
    (projToSpecCoeff (Coeff k) 13) (Spec.map (CommRingCat.ofHom (specialize k L)))
  rw [Stacks.ProjectiveCohomology.projToSpecCoeff_eq_projModelToSpec,
    Stacks.ProjectiveCohomology.projToSpecCoeff_eq_projModelToSpec]
  exact (Stacks.ProjectiveCohomology.isPullback_projModelToSpec (Coeff k) K 13 (specialize k L)).flip

instance project_proper (k : Type u) [CommRing k] : IsProper (project k) := by
  letI := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff (Coeff k) 13
  dsimp only [project]
  infer_instance

instance project_presentation (k : Type u) [Field k] : LocallyOfFinitePresentation (project k) := by
  letI : Smooth (projToSpecCoeff (Coeff k) 13) :=
    Stacks.AlgebraicGeometry.ProjPolyChart.smooth_projToSpecCoeff (Coeff k) 13
  letI : IsLocallyNoetherian (AlgebraicGeometry.Proj (polyGrading (Coeff k) 13)) :=
    LocallyOfFiniteType.isLocallyNoetherian (projToSpecCoeff (Coeff k) 13)
  dsimp only [project]
  infer_instance

end
end FanoThreefolds.PanelE.GenusNine.Existence
