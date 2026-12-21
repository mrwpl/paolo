import FanoThreefolds.NativeSpecialFamilyComparisonPencil
import FanoThreefolds.ClaudeGenusEightExistenceUnit04
import StacksFrontier.AlgebraicGeometry.ProjCoherentCohomologyFinite.Basic
import StacksFrontier.AlgebraicGeometry.ProjectiveChart.HypersurfaceChart
import Mathlib.AlgebraicGeometry.PullbackCarrier

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.ProjectiveCohomology (projModelMap projModelTwistTransport polyGradedMap
  irrelevant_le_map_polyGradedMap)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open FanoThreefolds.PanelE.GenusSix FanoThreefolds.PanelE.GenusSix.Existence
open FanoThreefolds.PanelE.Claude20261209.GenusEight.Ring (comap_iSup closed_square)

universe u
namespace FanoThreefolds.PanelF.SpecialFamilyComparison.GM
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

abbrev Ambient (R : Type u) [CommRing R] := AlgebraicGeometry.Proj (polyGrading R 10)

private theorem ringLine (R : Type u) [CommRing R] (d : ℤ) :
    Stacks.Ample.IsInvertibleModule (Ambient R) (twistingSheaf (polyGrading R 10) d) :=
  Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf _
    (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading R 10) d
attribute [local instance] ringLine

variable {R T : Type u} [CommRing R] [CommRing T]

def equation {d : ℕ} (P : polyGrading R 10 d) : (Ambient R).IdealSheafData :=
  zeroScheme _ (twistingSheaf (polyGrading R 10) (d : ℤ)) (degreeSection (polyGrading R 10) d P)

theorem equation_comap (h : R →+* T) {d : ℕ} (P : polyGrading R 10 d) (Q : polyGrading T 10 d)
    (eqn : MvPolynomial.map h P.val = Q.val) :
    (equation P).comap (projModelMap 10 h) = equation Q := by
  let f := projModelMap 10 h
  let L : (Ambient R).Modules := twistingSheaf (polyGrading R 10) (d : ℤ)
  let M : (Ambient T).Modules := twistingSheaf (polyGrading T 10) (d : ℤ)
  let e : (Scheme.Modules.pullback f).obj L ≅ M := projModelTwistTransport 10 h d
  let z := degreeSection (polyGrading R 10) d P
  letI : Stacks.Ample.IsInvertibleModule (Ambient T) ((Scheme.Modules.pullback f).obj L) :=
    isInvertible_pullbackObj f L
  have transport : e.hom.app ⊤ (pullbackGlobalSections f L z) = degreeSection (polyGrading T 10) d Q := by
    refine (congrArg (fun w : Γ((Scheme.Modules.pullback f).obj L,⊤) => e.hom.app ⊤ w)
      (pullbackGlobalSections_eq_pullbackSectionTop f L z)).trans ?_
    exact (Stacks.ProjectiveCohomology.projModelTwistTransport_app_top_degreeSection 10 h d P).trans
      (congrArg (degreeSection (polyGrading T 10) d) (Subtype.ext eqn))
  exact (Stacks.Divisors.zeroScheme_pullback f L z).symm.trans
    ((Stacks.Divisors.zeroScheme_congr_iso e (pullbackGlobalSections f L z)).symm.trans
      (congrArg (fun w : Γ(M,⊤) => zeroScheme (Ambient T) M w) transport))

abbrev NineForms (R : Type u) [CommRing R] := ∀ i : Nine, polyGrading R 10 (nineDegree i)

def incidence (H : NineForms R) : (Ambient R).IdealSheafData := ⨆ i, equation (H i)

variable {k : Type u} [Field k]

abbrev fieldForms (A : Forms k) : NineForms k := nineForm A.L A.F

theorem field_ideal (A : Forms k) : ideal A = incidence (fieldForms A) :=
  sectionIdeal_eq_nine A.L A.F

def familyForms (A : Forms (LineRing k)) : NineForms (LineRing k)
  | .inl i => mapForm C (coneQuadric k i)
  | .inr (.inl i) => A.L i
  | .inr (.inr _) => A.F

abbrev familyIdeal (A : Forms (LineRing k)) := incidence (familyForms A)
abbrev total (A : Forms (LineRing k)) := (familyIdeal A).subscheme
abbrev embed (A : Forms (LineRing k)) := (familyIdeal A).subschemeι
abbrev project (A : Forms (LineRing k)) := embed A ≫ projToSpecCoeff (LineRing k) 10

theorem proper (A : Forms (LineRing k)) : IsProper (project A) := by
  letI := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff (LineRing k) 10
  dsimp only [project,embed]
  infer_instance

theorem presentation (A : Forms (LineRing k)) : LocallyOfFinitePresentation (project A) := by
  letI : Smooth (projToSpecCoeff (LineRing k) 10) :=
    Stacks.AlgebraicGeometry.ProjPolyChart.smooth_projToSpecCoeff (LineRing k) 10
  letI : IsLocallyNoetherian (Ambient (LineRing k)) :=
    LocallyOfFiniteType.isLocallyNoetherian (projToSpecCoeff (LineRing k) 10)
  dsimp only [project,embed]
  infer_instance

variable (A : Forms (LineRing k)) (h : LineRing k →+* k) (scalar : h.comp C = RingHom.id k)
include scalar

theorem specialize_form (i : Nine) :
    MvPolynomial.map h (familyForms A i).val = (fieldForms (mapForms h A) i).val := by
  rcases i with i | (j | u)
  · change MvPolynomial.map h (MvPolynomial.map C (coneQuadric k i).val) = (coneQuadric k i).val
    rw [MvPolynomial.map_map,scalar,MvPolynomial.map_id]
  · rfl
  · rfl

theorem specialize_ideal :
    (familyIdeal A).comap (projModelMap 10 h) = ideal (mapForms h A) := by
  rw [field_ideal,familyIdeal,incidence,incidence,comap_iSup]
  apply congrArg iSup
  funext i
  exact equation_comap h _ _ (specialize_form A h scalar i)

/-- The specialization remembers both the Cartesian square and its ambient map. -/
theorem fibre :
    ∃ g : (ideal (mapForms h A)).subscheme ⟶ total A,
      IsPullback g (projection (mapForms h A)) (project A) (parameterPoint h) ∧
      g ≫ embed A = inclusion (mapForms h A) ≫ projModelMap 10 h := by
  obtain ⟨g,sq⟩ := closed_square (familyIdeal A) _ _ (specialize_ideal A h scalar)
  have ambient : IsPullback (projModelMap 10 h) (projToSpecCoeff k 10)
      (projToSpecCoeff (LineRing k) 10) (parameterPoint h) := by
    rw [Stacks.ProjectiveCohomology.projToSpecCoeff_eq_projModelToSpec,
      Stacks.ProjectiveCohomology.projToSpecCoeff_eq_projModelToSpec]
    exact (Stacks.ProjectiveCohomology.isPullback_projModelToSpec (LineRing k) k 10 h).flip
  exact ⟨g,sq.paste_vert ambient,sq.w⟩

/-- Only points over an admissible parameter need to lie in direction charts. -/
theorem chart_above (good : Admissible (mapForms h A)) (x : total A)
    (above : project A x = parameterPoint h (IsLocalRing.closedPoint k)) :
    ∃ b : Fin 10, x ∈ subschemeChart (embed A) b.succ := by
  obtain ⟨g,sq,tri⟩ := fibre A h scalar
  obtain ⟨z,hz,_⟩ := Scheme.exists_preimage_of_isPullback sq x (IsLocalRing.closedPoint k) above
  have cov := (directions _ good).ge (show z ∈ ⊤ from trivial)
  obtain ⟨b,hb⟩ := TopologicalSpace.Opens.mem_iSup.mp cov
  let U := Proj.basicOpen (polyGrading (LineRing k) 10) (X b.succ)
  have pre : projModelMap 10 h ⁻¹ᵁ U = Proj.basicOpen (polyGrading k 10) (X b.succ) :=
    (Proj.map_preimage_basicOpen (polyGradedMap (Fin 11) h)
      (irrelevant_le_map_polyGradedMap (Fin 11) h) (X b.succ)).trans
      (congrArg (Proj.basicOpen (polyGrading k 10)) (MvPolynomial.map_X h b.succ))
  refine ⟨b,?_⟩
  rw [← hz]
  change z ∈ (g ≫ embed A) ⁻¹ᵁ U
  rw [tri,Scheme.Hom.comp_preimage,pre]
  exact hb

end
end FanoThreefolds.PanelF.SpecialFamilyComparison.GM
