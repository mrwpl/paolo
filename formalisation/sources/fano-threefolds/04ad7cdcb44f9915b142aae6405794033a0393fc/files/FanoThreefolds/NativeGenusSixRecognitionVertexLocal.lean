import FanoThreefolds.NativeGenusSixRecognitionParameterDescent
import FanoThreefolds.NativeGenusSixRecognitionVertexParameters
import FanoThreefolds.NativeGenusSixConstructionVertexEquations
import StacksFrontier.AlgebraicGeometry.F6Rank89.IdealSheafStalk

/-! The local ring of the projective Plücker cone at its actual vertex.
The seven regular parameters descend from the polynomial local ring
through the closed immersion's stalk map. -/

open AlgebraicGeometry CategoryTheory IsLocalRing MvPolynomial
open Stacks.ProjectiveChart (dehomCoeff)

universe u v w
namespace FanoThreefolds.PanelE.GenusSixRecognition.ConeVertex
open GenusSix (coneIdeal coneQuadric)
open GenusSix.Vertex (point ambient chart point_mem_chart affineEquiv polynomialGerm origin)
open PanelG.RegularCut (equationIdeal)

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (k : Type u) [Field k]
local notation "P" => MvPolynomial (Fin 10) k

/-- The assertion for any realization of the localized quotient at
the affine origin. -/
theorem local_quotient {A : Type v} [CommRing A] [IsLocalRing A]
    [Algebra P A] [IsLocalization.AtPrime A (origin k).asIdeal]
    {B : Type w} [CommRing B] [IsLocalRing B] (f : A →+* B)
    (hf : Function.Surjective f) (ker : RingHom.ker f = (pfIdeal k).map (algebraMap P A)) :
    Module.IsMaximalCohenMacaulay B B ∧ ringKrullDim B = 7 := by
  let p := (origin k).asIdeal
  letI : p.IsPrime := (origin k).isPrime
  letI : IsNoetherianRing A := IsLocalization.isNoetherianRing p.primeCompl A inferInstance
  letI : IsNoetherianRing B := isNoetherianRing_of_surjective A B f hf
  let l := (parameterList k).map (algebraMap P A)
  have reg : RingTheory.Sequence.IsWeaklyRegular A l :=
    (sequence_regular k).of_isLocalization A p.primeCompl
  have meet : RingHom.ker f ⊓ Ideal.ofList l = Ideal.ofList l * RingHom.ker f := by
    unfold l
    rw [ker,← Ideal.map_ofList,← IsLocalization.map_inf p.primeCompl A,
      parameter_intersection,Ideal.map_mul]
  have rad : (RingHom.ker f ⊔ Ideal.ofList l).radical = maximalIdeal A := by
    unfold l
    rw [ker,← Ideal.map_ofList,← Ideal.map_sup,← IsLocalization.map_radical p.primeCompl A,
      parameter_radical]
    exact IsLocalization.AtPrime.map_eq_maximalIdeal p A
  obtain ⟨cm,dim⟩ := descent f hf l reg meet rad
  refine ⟨cm,?_⟩
  simpa only [l,List.length_map,sequence_length,Nat.cast_ofNat] using dim

/-- In the vertex coordinates the ambient projective stalk is the
localization of the ten-variable polynomial ring at the origin. -/
theorem germ_localization :
    letI := (polynomialGerm k).toAlgebra
    IsLocalization.AtPrime ((ambient k).presheaf.stalk (point k)) (origin k).asIdeal := by
  let U := chart k
  let v := point k
  let x : U.1 := ⟨v,point_mem_chart k⟩
  let p := U.2.primeIdealOf x
  let e := affineEquiv k
  letI : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
  have chartPrime : p = Spec.map e.toCommRingCatIso.inv (origin k) := by
    let r : Spec Γ(ambient k,U.1) := Spec.map e.toCommRingCatIso.inv (origin k)
    have value : U.2.fromSpec r = v := rfl
    exact U.2.fromSpec.isOpenEmbedding.injective
      ((U.2.fromSpec_primeIdealOf x).trans value.symm)
  have cmp : p.asIdeal.primeCompl.map e.symm = (origin k).asIdeal.primeCompl := by
    rw [chartPrime]
    exact RingEquiv.map_primeCompl_comap_eq e.symm (origin k).asIdeal
  letI := (ambient k).presheaf.algebra_section_stalk x
  letI : IsLocalization.AtPrime ((ambient k).presheaf.stalk v) p.asIdeal :=
    U.2.isLocalization_stalk x
  have loc := IsLocalization.isLocalization_of_base_ringEquiv (R := Γ(ambient k,U.1))
    p.asIdeal.primeCompl ((ambient k).presheaf.stalk v) e.symm
  rw [cmp] at loc
  exact loc

theorem stalk_ideal :
    AlgebraicGeometry.IdealSheafData.stalk (coneIdeal k) (point k) =
      (pfIdeal k).map (polynomialGerm k) := by
  rw [pfIdeal_eq,Ideal.map_span,← Set.range_comp',Ideal.span_range_eq_iSup]
  change AlgebraicGeometry.IdealSheafData.stalk
    (⨆ i : Fin 5, equationIdeal (coneQuadric k i)) (point k) = _
  rw [AlgebraicGeometry.IdealSheafData.stalk_eq_map_germ _ _ (chart k) (point_mem_chart k),
    Scheme.IdealSheafData.ideal_iSup,iSup_apply,Ideal.map_iSup]
  apply iSup_congr
  intro i
  rw [← AlgebraicGeometry.IdealSheafData.stalk_eq_map_germ
    (equationIdeal (coneQuadric k i)) (point k) (chart k) (point_mem_chart k),
    GenusSix.Vertex.equation_at_vertex]
  change Ideal.span {polynomialGerm k (dehomCoeff k (0 : Fin 11)
    (rename Fin.succ (PanelB.pluckerQuadrics k i).val))} = _
  rw [GenusSix.Vertex.dehom_vertexRename]

private theorem at_ambient_point {B : Type v} [CommRing B] [IsLocalRing B]
    (p : ambient k) (atVertex : p = point k)
    (f : (ambient k).presheaf.stalk p →+* B) (hf : Function.Surjective f)
    (ker : RingHom.ker f = AlgebraicGeometry.IdealSheafData.stalk (coneIdeal k) p) :
    Module.IsMaximalCohenMacaulay B B ∧ ringKrullDim B = 7 := by
  subst p
  letI := (polynomialGerm k).toAlgebra
  letI : IsLocalization.AtPrime ((ambient k).presheaf.stalk (point k)) (origin k).asIdeal :=
    germ_localization k
  exact local_quotient k f hf (ker.trans (stalk_ideal k))

/-- The actual local ring of the projective cone above its vertex is
Cohen–Macaulay of Krull dimension seven. -/
theorem vertex_stalk (x : (coneIdeal k).subscheme)
    (atVertex : (coneIdeal k).subschemeι x = point k) :
    let B := (coneIdeal k).subscheme.presheaf.stalk x
    Module.IsMaximalCohenMacaulay B B ∧ ringKrullDim B = 7 := by
  let j := (coneIdeal k).subschemeι
  refine at_ambient_point k (j x) atVertex (j.stalkMap x).hom (j.stalkMap_surjective x) ?_
  rw [← AlgebraicGeometry.IdealSheafData.stalk_ker_of_isClosedImmersion j x]
  exact congrArg (fun I => AlgebraicGeometry.IdealSheafData.stalk I (j x))
    (coneIdeal k).ker_subschemeι

end FanoThreefolds.PanelE.GenusSixRecognition.ConeVertex
