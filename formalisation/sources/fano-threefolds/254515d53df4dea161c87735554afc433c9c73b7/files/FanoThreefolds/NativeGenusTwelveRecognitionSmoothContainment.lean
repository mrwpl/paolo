import FanoThreefolds.NativeGenusTwelveRecognitionMarkedImage
import FanoThreefolds.NativeGenusTwelveRecognitionIntrinsicContainment

/-! The same admissible net realizes the marked point and the complete
linear system. It gives a closed inclusion meeting the smooth part of
the universal nine-equation presentation in the given fibre. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
universe u v
namespace FanoThreefolds.PanelE.GenusTwelveRecognition
open GenusTwelve (orderedDimension grassmannianIdeal sectionIdeal)
open PanelB.LinearSection (One embedding twistIso linearPart)
open PanelG.RegularCut (cutTwist)
open LowGenus GenusBound.GenericLine
open GenusTwelve.Family (total embed project)
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {Y : Scheme.{u}}
    (s : Y ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim Y = 3)

private theorem marked_values {R : Type v} [CommRing R] [Algebra k R] [IsDomain R]
    (A : One k 13 →ₗ[k] R) (inj : Function.Injective A)
    (ρ : R →ₐ[k] k) (f : Frame ρ) (o : Orders (LinearMap.range A) ρ) :
    ∃ (B : GenusTwelve.Net k) (b : Ordered.Coordinates k) (w : R) (x : Fin 3 → Fin 4 → R),
      LinearIndependent k B ∧ GenusTwelve.Admissible B ∧
      Submodule.span k (Set.range b) = ⊤ ∧ linearRelations B = LinearMap.ker (linearPart b) ∧
      w ≠ 0 ∧ ρ w = 1 ∧ (∀ r d, ρ (x r d) = 0) ∧ Ordered.RegularInitial B ∧
      ∀ q : GenusTwelve.Column, w^2 * A (b (GenusTwelve.position q)) =
        Grassmannian.plucker (Net.graph w x) q := by
  obtain ⟨L,lin,w,x,a,z,h⟩ := f.recovered_of_mobile o (f.mobile o)
  obtain ⟨B,ind,good,van⟩ := h.admissible_net o lin
  obtain ⟨b,hb,read⟩ := Ordered.lift_entries A inj w h.nonzero x (h.ordered_span o lin)
  have ew : ρ w = 1 := MvPolynomial.C_injective (Fin 3) k
    ((f.lead_zero w).symm.trans (h.ew.trans (map_one MvPolynomial.C).symm))
  have ex (r d) : ρ (x r d) = 0 := by
    have m : x r d ∈ RingHom.ker ρ ^ 1 := (h.tangent r d).2
    rw [pow_one] at m
    exact m
  exact ⟨B,b,w,x,ind,good,hb,Ordered.kernel A inj B good w h.nonzero x b hb read van,
    h.nonzero,ew,ex,(Infinitesimal.marked_jacobian h o lin B good van).2,read⟩

set_option maxHeartbeats 650000 in
theorem intrinsic_marked_net [IsIntegral Y] (v : AtVolume s dim 22)
    (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 13)) [IsClosedImmersion i]
    (ci : CompletePolarization s i) :
    ∃ (B : GenusTwelve.Net k) (b : Ordered.Coordinates k)
      (hb : Submodule.span k (Set.range b) = ⊤),
      LinearIndependent k B ∧ GenusTwelve.Admissible B ∧
      linearRelations B = LinearMap.ker (linearPart b) ∧
      grassmannianIdeal k ≤ (i ≫ embedding b hb).ker ∧
      Ordered.ThroughInitial (i ≫ embedding b hb) ∧ Ordered.RegularInitial B := by
  let a : Fin 14 := 0
  letI : Nonempty (subschemeChart i a) := ⟨⟨_,chart_contains_generic i a s ci⟩⟩
  letI := chartAlgebra i a
  obtain ⟨A,ρ,inj,ev,o,⟨f⟩,_⟩ := marked_chart s dim v i ci a
  obtain ⟨B,b,w,x,ind,good,hb,lin,nw,ew,ex,reg,read⟩ := marked_values A inj ρ f o
  have act (q : GenusTwelve.Column) :
      w^2 * normalized i a (b (GenusTwelve.position q)).val =
        Grassmannian.plucker (Net.graph w x) q :=
    (congrArg (w^2 * ·) (ev (b (GenusTwelve.position q))).symm).trans (read q)
  exact ⟨B,b,hb,ind,good,lin,Ordered.graph_inside i a b hb w nw x act,
    Ordered.through_graph i a b hb w x act ρ ew ex,reg⟩

private theorem marked_prior_kernel {P Q X : Scheme.{u}} (i : X ⟶ P) (e : P ⟶ Q) :
    e.ker ≤ (i ≫ e).ker := by
  rw [Scheme.Hom.ker_comp,← Scheme.IdealSheafData.map_bot e]
  exact (Scheme.IdealSheafData.map_gc e).monotone_u bot_le

set_option maxHeartbeats 680000 in
theorem intrinsic_smooth_containment [IsIntegral Y] (v : AtVolume s dim 22)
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
      ∃ (g : Y ⟶ total B) (U : (total B).Opens),
        IsClosedImmersion g ∧ g ≫ embed B = j ∧ g ≫ project B = s ∧
        g (genericPoint Y) ∈ U ∧ SmoothOfRelativeDimension 3 (U.ι ≫ project B) ∧
        (IsOpenImmersion g → PreconnectedSpace (total B) → Presentation s) := by
  obtain ⟨B,p,hp,ind,good,lin,inside,mark,reg⟩ := intrinsic_marked_net s dim v i ci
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
  have sub : sectionIdeal B ≤ j.ker := join.le.trans (sup_le inside (marked_prior_kernel i e))
  have rest : LinearRestriction j B := linear_restriction s i ci p hp B lin
  letI : IsClosedImmersion j := inferInstanceAs (IsClosedImmersion (i ≫ embedding p hp))
  have kb : (embed B).ker = sectionIdeal B :=
    (GenusTwelve.familyIdeal B).ker_subschemeι.trans (GenusTwelve.familyIdeal_eq B)
  let g := IsClosedImmersion.lift (embed B) j (kb.le.trans sub)
  have fac : g ≫ embed B = j := IsClosedImmersion.lift_fac _ _ _
  letI : IsClosedImmersion (g ≫ embed B) := fac.symm ▸ (inferInstance : IsClosedImmersion j)
  letI : IsClosedImmersion g := IsClosedImmersion.of_comp_isClosedImmersion g (embed B)
  have fieldG : g ≫ project B = s := by
    unfold project
    rw [← Category.assoc,fac,tri]
  have through : Ordered.ThroughInitial (g ≫ embed B) := by rw [fac]; exact mark
  obtain ⟨U,hit,sm⟩ := Ordered.meets_smooth B reg g through
  refine ⟨B,e,j,L,ind,good,indL,basis,plane,rfl,inferInstance,tri,join,sub,⟨pol⟩,rest,
    g,U,inferInstance,fac,fieldG,hit,sm,?_⟩
  intro op conn
  letI : IsOpenImmersion g := op
  letI : PreconnectedSpace (total B) := conn
  have clopen : IsClopen (Set.range g) :=
    ⟨g.isClosedEmbedding.isClosed_range,g.isOpenEmbedding.isOpen_range⟩
  have onto : Function.Surjective g := Set.range_eq_univ.mp (clopen.eq_univ (Set.range_nonempty g))
  letI : IsIso g := (isIso_iff_isOpenImmersion_and_surjective g).mpr ⟨op,⟨onto⟩⟩
  have eq : j.ker = sectionIdeal B := (congrArg Scheme.Hom.ker fac).symm.trans
    ((Scheme.Hom.ker_comp_of_isIso g (embed B)).trans kb)
  exact ⟨B,i,e,j,L,ind,good,inferInstance,ci,indL,basis,plane,rfl,inferInstance,tri,eq,
    eq.trans join,GenusTwelve.suppliedIdentification_of_kernel j s B tri eq,⟨pol⟩,rest⟩

end FanoThreefolds.PanelE.GenusTwelveRecognition
