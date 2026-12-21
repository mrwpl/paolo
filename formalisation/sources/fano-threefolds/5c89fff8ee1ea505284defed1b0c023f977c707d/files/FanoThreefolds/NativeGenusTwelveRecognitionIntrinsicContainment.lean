import FanoThreefolds.NativeGenusTwelveRecognitionContainment
import FanoThreefolds.NativeGenusTwelveRecognitionIntrinsic
import FanoThreefolds.NativeGenusTwelveConstructionGeometry

/-! Intrinsic reconstruction up to the final comparison of the two ideals.
The closed immersion lands in the actual common isotropic scheme, and its
linear kernel and polarization already have the required descriptions. -/

open AlgebraicGeometry CategoryTheory
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
universe u
namespace FanoThreefolds.PanelE.GenusTwelveRecognition
open GenusTwelve (orderedDimension grassmannianIdeal sectionIdeal)
open PanelB.LinearSection (One embedding twistIso linearPart)
open PanelG.RegularCut (cutTwist)
open LowGenus GenusBound.GenericLine
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {Y : Scheme.{u}}
    (s : Y ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim Y = 3)

set_option maxHeartbeats 650000 in
theorem intrinsic_net [IsIntegral Y] (v : AtVolume s dim 22)
    (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 13)) [IsClosedImmersion i]
    (ci : CompletePolarization s i) :
    ∃ (B : GenusTwelve.Net k) (b : Ordered.Coordinates k)
      (hb : Submodule.span k (Set.range b) = ⊤),
      LinearIndependent k B ∧ GenusTwelve.Admissible B ∧
      linearRelations B = LinearMap.ker (linearPart b) ∧
      grassmannianIdeal k ≤ (i ≫ embedding b hb).ker := by
  let a : Fin 14 := 0
  letI : Nonempty (subschemeChart i a) := ⟨⟨_,chart_contains_generic i a s ci⟩⟩
  letI := chartAlgebra i a
  obtain ⟨A,ρ,inj,ev,o,⟨f⟩,_⟩ := marked_chart s dim v i ci a
  obtain ⟨B,b,w,x,ind,good,hb,lin,nw,read⟩ := Ordered.frame_values A inj ρ f o
  refine ⟨B,b,hb,ind,good,lin,Ordered.graph_inside i a b hb w nw x ?_⟩
  intro q
  exact (congrArg (w^2 * ·) (ev (b (GenusTwelve.position q))).symm).trans (read q)

private theorem prior_kernel {P Q X : Scheme.{u}} (i : X ⟶ P) (e : P ⟶ Q) :
    e.ker ≤ (i ≫ e).ker := by
  rw [Scheme.Hom.ker_comp,← Scheme.IdealSheafData.map_bot e]
  exact (Scheme.IdealSheafData.map_gc e).monotone_u bot_le

set_option maxHeartbeats 680000 in
theorem intrinsic_containment [IsIntegral Y] (v : AtVolume s dim 22)
    (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 13)) [IsClosedImmersion i]
    (ci : CompletePolarization s i) :
    ∃ (B : GenusTwelve.Net k)
      (b : AlgebraicGeometry.Proj (polyGrading k 13) ⟶ GenusTwelve.Plane k)
      (j : Y ⟶ GenusTwelve.Plane k) (L : Fin 196 → polyGrading k orderedDimension 1),
      LinearIndependent k B ∧ GenusTwelve.Admissible B ∧
      LinearIndependent k L ∧ Submodule.span k (Set.range L) = linearRelations B ∧
      LinearThirteenPlane b L ∧ i ≫ b = j ∧
      IsClosedImmersion j ∧ j ≫ projToSpecCoeff k orderedDimension = s ∧
      sectionIdeal B = grassmannianIdeal k ⊔ b.ker ∧ sectionIdeal B ≤ j.ker ∧
      Nonempty (cutTwist j 1 ≅ sheafDual (canonicalBundle s)) ∧ LinearRestriction j B ∧
      (j.ker ≤ sectionIdeal B → Presentation s) := by
  obtain ⟨B,p,hp,ind,good,lin,inside⟩ := intrinsic_net s dim v i ci
  obtain ⟨L,indL,span,plane⟩ := linear_plane p hp
  let e := embedding p hp
  let j := i ≫ e
  have tri : j ≫ projToSpecCoeff k orderedDimension = s := (Category.assoc _ _ _).trans
    ((congrArg (i ≫ ·) plane.2.1).trans ci.1)
  let pol : cutTwist j 1 ≅ sheafDual (canonicalBundle s) :=
    ((Scheme.Modules.pullbackComp i e).app
      (twistingSheaf (polyGrading k orderedDimension) 1)).symm ≪≫
      (Scheme.Modules.pullback i).mapIso (twistIso p hp 1) ≪≫ ci.2.1.some
  have basis := span.trans lin.symm
  have join := Ordered.section_join B e L basis plane
  have sub : sectionIdeal B ≤ j.ker := join.le.trans (sup_le inside (prior_kernel i e))
  have rest : LinearRestriction j B := linear_restriction s i ci p hp B lin
  letI : IsClosedImmersion j := inferInstanceAs (IsClosedImmersion (i ≫ embedding p hp))
  refine ⟨B,e,j,L,ind,good,indL,basis,plane,rfl,inferInstance,tri,join,sub,⟨pol⟩,rest,?_⟩
  intro rev
  have eq := le_antisymm rev sub
  exact ⟨B,i,e,j,L,ind,good,inferInstance,ci,indL,basis,plane,rfl,inferInstance,tri,eq,
    eq.trans join,GenusTwelve.suppliedIdentification_of_kernel j s B tri eq,⟨pol⟩,rest⟩

end FanoThreefolds.PanelE.GenusTwelveRecognition
