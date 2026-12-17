import FanoThreefolds.NativeGenusEightRecognitionDegreeRigidity
import FanoThreefolds.NativeGenusEightRecognitionAmbientComponent

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

universe u
namespace FanoThreefolds.PanelE.GenusEightRecognition.Slice

open API20261208.GenusEight API20261208.GenusEight.Frame
open PanelB.LinearSection LowGenus

attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
  ambientInv polInv recognitionDivisorInvertible MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3)

private theorem degree_of_complete (v : AtVolume s dim 14)
    (j : X ⟶ Plane k) [IsClosedImmersion j] (tri : j ≫ projToSpecCoeff k 14 = s)
    (ePol : sectionTwist j 1 ≅ sheafDual (canonicalBundle s)) :
    power j 3 dim.le = 14 := by
  subst s
  let q := j ≫ projToSpecCoeff k 14
  let A := sheafDual (canonicalBundle q)
  letI : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible q dim
  letI : Stacks.Ample.IsInvertibleModule X (pol j 1) := polInv j 1
  refine (PanelG.RegularCut.intersectionNumber_restricted_source (projToSpecCoeff k 14) j 3 dim.le
    (fun _ => twistingSheaf (polyGrading k 14) 1)).trans ?_
  exact (intersectionNumber_eq_of_forall_iso k q (𝟙 X) 3 dim.le
    (fun _ => sectionTwist j 1) (fun _ => A) (fun _ => ⟨ePol⟩)).trans v.2.2.2

set_option maxHeartbeats 820000 in
/-- The supplied equations give the whole image ideal. At no point do
we assume that any of the intermediate sections are smooth. -/
theorem section_equality [IsIntegral X] (v : AtVolume s dim 14)
    (i : X ⟶ AlgebraicGeometry.Proj (polyGrading k 9)) [IsClosedImmersion i]
    (ci : CompletePolarization s i)
    (b : Fin 15 → polyGrading k 9 1) (hb : Submodule.span k (Set.range b) = ⊤)
    (ind : LinearIndependent k (equations b))
    (van : ∀ a, PanelG.RegularCut.equationIdeal (equations b a) ≤ i.ker) :
    i.ker = restrictedIdeal b := by
  obtain ⟨L,_,_,plane⟩ := linear_plane b hb
  let e := embedding b hb
  let j := i ≫ e
  have tri : j ≫ projToSpecCoeff k 14 = s := (Category.assoc _ _ _).trans
    ((congrArg (i ≫ ·) plane.2.1).trans ci.1)
  let iso : sectionTwist j 1 ≅ sheafDual (canonicalBundle s) :=
    ((Scheme.Modules.pullbackComp i e).app (twistingSheaf (polyGrading k 14) 1)).symm ≪≫
      (Scheme.Modules.pullback i).mapIso (twistIso b hb 1) ≪≫ ci.2.1.some
  have mass : power j 3 dim.le = 14 := degree_of_complete s dim v j tri iso
  let G := grassmannIdeal k
  letI : IsIntegral G.subscheme := ambient_integral k
  letI := ambient_smoothDim k
  letI := SmoothOfRelativeDimension.smooth 8 (ambientBase k)
  have cm : IsCohenMacaulay G.subscheme :=
    isCohenMacaulay_of_isRegular (isRegular_of_smooth_over_field (ambientBase k))
  have cut : sumCut G.subschemeι.ker rowIdeal L = G ⊔ e.ker := by
    change sumCut G.subschemeι.ker rowIdeal L = G ⊔ (embedding b hb).ker
    rw [G.ker_subschemeι,plane.2.2.1] <;> rfl
  have rel : restrictedIdeal b ≤ i.ker := iSup_le van
  have eqs : G ⊔ e.ker ≤ j.ker := by
    rw [← grassmann_comap b hb] at rel
    change G.comap e ≤ i.ker at rel
    rw [show j = i ≫ e from rfl,Scheme.Hom.ker_comp]
    have map := (Scheme.IdealSheafData.map_gc e).monotone_u rel
    rwa [Stacks.IdealSheaf.map_comap_of_isClosedImmersion] at map
  have comp : Component j (sumCut G.subschemeι.ker rowIdeal L) := by
    rw [cut]
    exact ⟨eqs,fun _ h _ _ => component_in_ambient s dim v i ci b hb ind van h⟩
  have same := (rigidity j dim 5 G.subschemeι (d := 8) (ambient_dimension k) (by decide) L comp).2.2
    cm ((TestSlice.ambient_degree_fourteen k).trans mass.symm).le
  rw [cut] at same
  have top : i.ker.map e = (restrictedIdeal b).map e := by
    rw [← grassmann_comap b hb]
    change i.ker.map e = (G.comap e).map e
    rw [← Scheme.Hom.ker_comp,
      Stacks.IdealSheaf.map_comap_of_isClosedImmersion]
    exact same.symm
  simpa only [Scheme.IdealSheafData.comap_map_of_isClosedImmersion] using
    congrArg (fun I : (Plane k).IdealSheafData => I.comap e) top

end FanoThreefolds.PanelE.GenusEightRecognition.Slice
