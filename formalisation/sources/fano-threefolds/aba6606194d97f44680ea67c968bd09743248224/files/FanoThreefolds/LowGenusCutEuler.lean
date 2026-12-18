import FanoThreefolds.QuadricsImageIdentification
import FanoThreefolds.PanelEGenusFiveModel

open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open FanoThreefolds.PanelG.RegularCut

universe u
namespace FanoThreefolds.PanelE.LowGenus
attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] cutBaseInvertible cutTwistInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
@[instance_reducible] private noncomputable local instance recognitionEulerTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules := Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property
variable {k : Type u} [Field k] {N : ℕ}

noncomputable abbrev projectiveCutEuler {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N)) [IsClosedImmersion j] (n : ℤ) : ℤ :=
  @eulerCharacteristic k _ X (j ≫ projToSpecCoeff k N) inferInstance (cutTwist j n)
    (SheafOfModules.isCoherent_of_isInvertible k (j ≫ projToSpecCoeff k N) _)

noncomputable def projectiveCutPower {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N)) (H : X.Modules)
    [Stacks.Ample.IsInvertibleModule X H] (e : cutTwist j 1 ≅ H) (n : ℤ) :
    cutTwist j n ≅ Stacks.Ample.tensorPowModule X H n := by
  let T := twistingSheaf (polyGrading k N) 1
  letI : Stacks.Ample.IsInvertibleModule X ((Scheme.Modules.pullback j).obj T) := isInvertible_pullbackObj j T
  exact (Scheme.Modules.pullback j).mapIso
      (Stacks.AlgebraicGeometry.ProjTwistPowers.tensorPowModuleIsoTwistingSheaf (polyGrading k N)
        (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin (N+1)) k) n).symm ≪≫
    Stacks.AlgebraicGeometry.HyperplaneTwistSequence.pullbackTensorPowModuleIntIso j T n ≪≫
    Stacks.AlgebraicGeometry.HyperplaneTwistSequence.tensorPowModuleIsoOfIsoInt X _ H e n

/-- A single genuine Cartier equation subtracts the Euler characteristic of the
twist by minus its degree, including on a singular ambient scheme. -/
theorem projectiveCutEuler_step {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N)) [IsClosedImmersion j] (f : Form k N)
    (reg : IsRegularSection X.sheaf.obj X.ringCatSheaf.property (cutSection j f)) (n : ℤ) :
    projectiveCutEuler ((cutIdeal j f).subschemeι ≫ j) n =
      projectiveCutEuler j n - projectiveCutEuler j (n-(f.1 : ℤ)) := by
  let p := projToSpecCoeff k N
  let D := cutIdeal j f
  let i := D.subschemeι
  let A := cutTwist j (n-(f.1 : ℤ))
  let L := cutTwist j (f.1 : ℤ)
  let B := cutTwist j n
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (j ≫ p)
  letI : IsLocallyNoetherian D.subscheme := isLocallyNoetherian_of_isClosedImmersion i
  letI : A.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k (j ≫ p) A
  letI : B.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k (j ≫ p) B
  letI : ((Scheme.Modules.pullback i).obj B).IsCoherent := isCoherent_pullback i B
  letI : (cutTwist (i ≫ j) n).IsCoherent := SheafOfModules.isCoherent_of_isInvertible k ((i ≫ j) ≫ p) _
  have cut := quadrics_regularCut_euler (j ≫ p) L (cutSection j f) reg D rfl A B
    (cutTwistProduct j (n-(f.1 : ℤ)) f.1 n (by omega))
  let comp : (Scheme.Modules.pullback i).obj B ≅ cutTwist (i ≫ j) n :=
    (Scheme.Modules.pullbackComp i j).app (twistingSheaf (polyGrading k N) n)
  exact (quadrics_euler_congr_map (Category.assoc i j p) (cutTwist (i ≫ j) n)).trans
    ((eulerCharacteristic_eq_of_iso k (i ≫ j ≫ p) comp).symm.trans cut)

theorem projectiveCutEuler_overIso {X Y : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N)) [IsClosedImmersion j]
    (b : Y ⟶ AlgebraicGeometry.Proj (polyGrading k N)) [IsClosedImmersion b]
    (e : Y ≅ X) (triangle : e.hom ≫ j = b) (n : ℤ) :
    projectiveCutEuler b n = projectiveCutEuler j n := by
  subst b
  let p := projToSpecCoeff k N
  let L := cutTwist j n
  letI : L.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k (j ≫ p) L
  letI := isInvertible_pullbackObj e.hom L
  letI : ((Scheme.Modules.pullback e.hom).obj L).IsCoherent :=
    SheafOfModules.isCoherent_of_isInvertible k (e.hom ≫ j ≫ p) _
  letI : (cutTwist (e.hom ≫ j) n).IsCoherent :=
    SheafOfModules.isCoherent_of_isInvertible k ((e.hom ≫ j) ≫ p) _
  let cmp : (Scheme.Modules.pullback e.hom).obj L ≅ cutTwist (e.hom ≫ j) n :=
    (Scheme.Modules.pullbackComp e.hom j).app (twistingSheaf (polyGrading k N) n)
  refine (quadrics_euler_congr_map (Category.assoc e.hom j p) (cutTwist (e.hom ≫ j) n)).trans
    ((eulerCharacteristic_eq_of_iso k (e.hom ≫ j ≫ p) cmp).symm.trans ?_)
  change eulerCharacteristic k (e.hom ≫ j ≫ p) ((Scheme.Modules.pullback e.hom).obj L) =
    eulerCharacteristic k (j ≫ p) L
  simp only [eulerCharacteristic_eq_finsum]
  exact finsum_congr fun q => congrArg (fun r : ℕ => (-1 : ℤ)^q * (r : ℤ))
    (finrank_cohomologyOverField_pullback k e.hom (j ≫ p) L q)

/-- The Euler function of a regular projective intersection is determined by the
ordered degrees. No smoothness or integrality of the cuts is required. -/
theorem projectiveCutEuler_tower {X : Scheme.{u}}
    {j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N)} {ls : List (Form k N)}
    (t : CutTower k N j ls) : ∀ [IsClosedImmersion j] (n : ℤ),
      projectiveCutEuler j n =
        (ls.map (fun a => a.1)).foldl (fun (h : ℤ → ℤ) (d : ℕ) z => h z - h (z-(d:ℤ)))
          (projectiveCutEuler (𝟙 (AlgebraicGeometry.Proj (polyGrading k N)))) n := by
  induction t with
  | nil => intro _ n; rfl
  | @snoc X j ls prev f reg ih =>
    intro _ n
    letI := prev.closedImmersion
    rw [projectiveCutEuler_step j f reg n, ih n, ih (n-(f.1:ℤ))]
    simp only [List.map_append,List.map_cons,List.map_nil,List.foldl_append,List.foldl_cons,List.foldl_nil]
  | @overIso X Y j b xs prev e tri ih =>
    intro _ n
    letI := prev.closedImmersion
    exact (projectiveCutEuler_overIso j b e tri n).trans (ih n)

end FanoThreefolds.PanelE.LowGenus
