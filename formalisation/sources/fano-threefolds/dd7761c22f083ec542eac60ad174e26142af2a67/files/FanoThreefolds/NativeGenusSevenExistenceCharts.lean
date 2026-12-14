import FanoThreefolds.NativeGenusSevenExistenceChartKernel
import FanoThreefolds.APIGenusEightConstructionUnit15

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open FanoThreefolds.PanelE.API20261208.GenusEight.Frame (samePresentation samePresentation_apply)
universe u
namespace FanoThreefolds.PanelE.GenusSeven.Existence
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

variable (k : Type u) [Field k]

private abbrev chartSections (m : Fin 16) :=
  Γ((familyIdeal k).subscheme, subschemeChart (familyIdeal k).subschemeι m)

private abbrev schemePresentation (m : Fin 16) :
    MvPolynomial (Fin 15) (Coeff k) →+* chartSections k m :=
  chartPresentation (R := Coeff k) (n := 15) (familyIdeal k).subschemeι m

private theorem quotientChart_surjective (m : Fin 16) :
    Function.Surjective (quotientChart k m) := by
  have ext : Function.Surjective (chartExtension k m) :=
    PolynomialExtension.extend_surjective (ι := Index) (Flag.graphAlgebra (k := k) m)
      (Flag.graphAlgebra_surjective (k := k) m)
  exact (Ideal.Quotient.mk_surjective (I := Ideal.span (Set.range (relativeRow k m)))).comp ext

private theorem schemePresentation_surjective (m : Fin 16) :
    Function.Surjective (schemePresentation k m) :=
  @chartPresentation_surjective (Coeff k) _ 15 (familyIdeal k).subscheme
    (familyIdeal k).subschemeι m
    (inferInstanceAs (IsClosedImmersion (familyIdeal k).subschemeι))

private theorem presentationWithValues {A B S : Type*} [CommRing A] [CommRing B] [CommRing S]
    (f : A →+* B) (g : A →+* S) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (ker : RingHom.ker f = RingHom.ker g) :
    ∃ e : B ≃+* S, ∀ p : A, e (f p) = g p :=
  ⟨samePresentation f g hf hg ker, samePresentation_apply f g hf hg ker⟩

private theorem chartWithValues (m : Fin 16) :
    ∃ e : relativeRing k m ≃+* chartSections k m, ∀ p : MvPolynomial (Fin 15) (Coeff k),
      e (quotientChart k m p) = schemePresentation k m p :=
  @presentationWithValues (MvPolynomial (Fin 15) (Coeff k)) (relativeRing k m) (chartSections k m)
    _ _ _ (quotientChart k m) (schemePresentation k m)
    (quotientChart_surjective k m) (schemePresentation_surjective k m) (relativeChartKernel k m)

def relativeChart (m : Fin 16) :
    relativeRing k m ≃+* Γ((familyIdeal k).subscheme, subschemeChart (familyIdeal k).subschemeι m) :=
  (chartWithValues k m).choose

private theorem relativeChart_apply (m : Fin 16) (p : MvPolynomial (Fin 15) (Coeff k)) :
    relativeChart k m (quotientChart k m p) = schemePresentation k m p := by
  change (chartWithValues k m).choose (quotientChart k m p) = schemePresentation k m p
  exact (chartWithValues k m).choose_spec p

private theorem quotientChart_C (m : Fin 16) (a : Coeff k) :
    quotientChart k m (C a) = algebraMap (Coeff k) (relativeRing k m) a :=
  congrArg (Ideal.Quotient.mk (Ideal.span (Set.range (relativeRow k m))))
    (PolynomialExtension.extend_C (Flag.graphAlgebra (k := k) m) a)

theorem chart_structure_map (m : Fin 16) :
    ((project k).appLE ⊤ (subschemeChart (familyIdeal k).subschemeι m) le_top).hom.comp
        (Scheme.ΓSpecIso (.of (Coeff k))).symm.commRingCatIsoToRingEquiv.toRingHom =
      (relativeChart k m).toRingHom.comp (algebraMap (Coeff k) (relativeRing k m)) := by
  refine RingHom.ext fun a => ?_
  exact (chartPresentation_C (R := Coeff k) (n := 15) (familyIdeal k).subschemeι m a).symm.trans
    ((relativeChart_apply k m (C a)).symm.trans
      (congrArg (relativeChart k m) (quotientChart_C k m a)))

end
end FanoThreefolds.PanelE.GenusSeven.Existence
