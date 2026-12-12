import FanoThreefolds.NativeGenusNineExistenceAmbientEquations
import FanoThreefolds.NativeGenusNineExistencePolynomialExtension
import FanoThreefolds.NativeGenusNineExistenceFamilyCover
import FanoThreefolds.NativeGenusNineConstructionExchange
import FanoThreefolds.APIGenusEightConstructionUnit15

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.ProjectiveCohomology (projModelMap)
open FanoThreefolds.PanelE.API20261208.GenusEight.Frame (samePresentation samePresentation_apply)
universe u
namespace FanoThreefolds.PanelE.GenusNine.Existence
open Transversal (chartIndex)
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

variable (k : Type u) [Field k]

abbrev chartExtension (m : Fin 3 → Bool) :=
  PolynomialExtension.extend (LinearAmbient.exchange (k := k) m)

abbrev relativeRow (m : Fin 3 → Bool) (i : Fin 3) :=
  chartExtension k m (dehomCoeff (Coeff k) (chartIndex m) (universalForm k i).val)

abbrev relativeRing (m : Fin 3 → Bool) :=
  MvPolynomial LinearAmbient.Vars.{u} (Coeff k) ⧸ Ideal.span (Set.range (relativeRow k m))

private abbrev quotientChart (m : Fin 3 → Bool) :=
  (Ideal.Quotient.mk (Ideal.span (Set.range (relativeRow k m)))).comp (chartExtension k m)

private theorem oldKernel (m : Fin 3 → Bool) :
    RingHom.ker (LinearAmbient.exchange (k := k) m).toRingHom = ambientChartIdeal k (chartIndex m) := by
  rw [← ambientPresentation_kernel]
  ext p
  let e : Γ((lagrangianIdeal k).subscheme, Transversal.openChart k m) ≃+*
      MvPolynomial LinearAmbient.Vars.{u} k :=
    (Transversal.cellRing k m).trans (renameEquiv k Equiv.ulift.symm).toRingEquiv
  change e (chartPresentation (lagrangianIdeal k).subschemeι (chartIndex m) p) = 0 ↔
    chartPresentation (lagrangianIdeal k).subschemeι (chartIndex m) p = 0
  exact ⟨fun h => e.injective (h.trans (map_zero e).symm),
    fun h => (congrArg e h).trans (map_zero e)⟩

theorem relativeChartKernel (m : Fin 3 → Bool) :
    RingHom.ker (quotientChart k m) =
      RingHom.ker (chartPresentation (familyIdeal k).subschemeι (chartIndex m)) := by
  let t := chartIndex m
  let A := Coeff k
  let ext := chartExtension k m
  let G := (ambientChartIdeal k t).map (MvPolynomial.map (C : k →+* A))
  let H : Ideal (MvPolynomial (Fin 13) A) :=
    Ideal.span (Set.range fun i => dehomCoeff A t (universalForm k i).val)
  have he : RingHom.ker ext = G :=
    (PolynomialExtension.ker_extend (LinearAmbient.exchange (k := k) m)).trans
      (congrArg (fun I => Ideal.map (MvPolynomial.map (C : k →+* A)) I) (oldKernel k m))
  have row : H.map ext = Ideal.span (Set.range (relativeRow k m)) := by
    change (Ideal.span (Set.range fun i : Fin 3 => dehomCoeff A t (universalForm k i).val)).map ext = _
    rw [Ideal.map_span, ← Set.range_comp] <;> rfl
  have left : RingHom.ker (quotientChart k m) = G ⊔ H := by
    rw [quotientChart, ← RingHom.comap_ker, Ideal.mk_ker, ← row]
    exact (Ideal.comap_map_of_surjective' ext
      (PolynomialExtension.extend_surjective _ (LinearAmbient.exchange_surj m)) H).trans
        ((congrArg (H ⊔ ·) he).trans (sup_comm _ _))
  rw [left]
  let e := (sectionsChartEquiv A t).toRingHom
  have atPivot : (familyIdeal k).ideal (pivotOpen A t) = (G ⊔ H).map e := by
    rw [familyIdeal, Scheme.IdealSheafData.ideal_sup, Pi.sup_apply, Ideal.map_sup]
    apply congrArg₂ (· ⊔ ·) (relativeAmbient_pivot k t)
    exact forms_pivot A (fun _ : Fin 3 => 1) (universalForm k) t
  have kerApp : (familyIdeal k).subschemeι.ker.ideal (pivotOpen A t) =
      RingHom.ker ((familyIdeal k).subschemeι.app (pivotOpen A t).1).hom := by rw [Scheme.Hom.ker_apply]
  have after : RingHom.ker ((familyIdeal k).subschemeι.app (pivotOpen A t).1).hom = (G ⊔ H).map e :=
    kerApp.symm.trans
      ((congrArg (fun I : (AlgebraicGeometry.Proj (polyGrading A 13)).IdealSheafData => I.ideal (pivotOpen A t))
        (Scheme.IdealSheafData.ker_subschemeι (familyIdeal k))).trans atPivot)
  change G ⊔ H = (RingHom.ker ((familyIdeal k).subschemeι.app (pivotOpen A t).1).hom).comap e
  rw [after, Ideal.comap_map_of_bijective e (sectionsChartEquiv A t).bijective]

private abbrev chartSections (m : Fin 3 → Bool) :=
  Γ((familyIdeal k).subscheme, subschemeChart (familyIdeal k).subschemeι (chartIndex m))

private abbrev schemePresentation (m : Fin 3 → Bool) :
    MvPolynomial (Fin 13) (Coeff k) →+* chartSections k m :=
  chartPresentation (R := Coeff k) (n := 13) (familyIdeal k).subschemeι (chartIndex m)

private theorem quotientChart_surjective (m : Fin 3 → Bool) :
    Function.Surjective (quotientChart k m) := by
  have ext : Function.Surjective (chartExtension k m) :=
    PolynomialExtension.extend_surjective (LinearAmbient.exchange (k := k) m)
      (LinearAmbient.exchange_surj (k := k) m)
  exact (Ideal.Quotient.mk_surjective (I := Ideal.span (Set.range (relativeRow k m)))).comp ext

private theorem schemePresentation_surjective (m : Fin 3 → Bool) :
    Function.Surjective (schemePresentation k m) :=
  @chartPresentation_surjective (Coeff k) _ 13 (familyIdeal k).subscheme
    (familyIdeal k).subschemeι (chartIndex m)
    (inferInstanceAs (IsClosedImmersion (familyIdeal k).subschemeι))

private theorem presentationWithValues {A B S : Type*} [CommRing A] [CommRing B] [CommRing S]
    (f : A →+* B) (g : A →+* S) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (ker : RingHom.ker f = RingHom.ker g) :
    ∃ e : B ≃+* S, ∀ p : A, e (f p) = g p :=
  ⟨samePresentation f g hf hg ker, samePresentation_apply f g hf hg ker⟩

private theorem chartWithValues (m : Fin 3 → Bool) :
    ∃ e : relativeRing k m ≃+* chartSections k m, ∀ p : MvPolynomial (Fin 13) (Coeff k),
      e (quotientChart k m p) = schemePresentation k m p :=
  @presentationWithValues (MvPolynomial (Fin 13) (Coeff k)) (relativeRing k m) (chartSections k m)
    _ _ _ (quotientChart k m) (schemePresentation k m)
    (quotientChart_surjective k m) (schemePresentation_surjective k m) (relativeChartKernel k m)

def relativeChart (m : Fin 3 → Bool) :
    relativeRing k m ≃+* Γ((familyIdeal k).subscheme, subschemeChart (familyIdeal k).subschemeι (chartIndex m)) :=
  (chartWithValues k m).choose

private theorem relativeChart_apply (m : Fin 3 → Bool) (p : MvPolynomial (Fin 13) (Coeff k)) :
    relativeChart k m (quotientChart k m p) = schemePresentation k m p := by
  change (chartWithValues k m).choose (quotientChart k m p) = schemePresentation k m p
  exact (chartWithValues k m).choose_spec p

private theorem quotientChart_C (m : Fin 3 → Bool) (a : Coeff k) :
    quotientChart k m (C a) = algebraMap (Coeff k) (relativeRing k m) a :=
  congrArg (Ideal.Quotient.mk (Ideal.span (Set.range (relativeRow k m))))
    (PolynomialExtension.extend_C (LinearAmbient.exchange (k := k) m) a)

theorem chart_structure_map (m : Fin 3 → Bool) :
    ((project k).appLE ⊤ (subschemeChart (familyIdeal k).subschemeι (chartIndex m)) le_top).hom.comp
        (Scheme.ΓSpecIso (.of (Coeff k))).symm.commRingCatIsoToRingEquiv.toRingHom =
      (relativeChart k m).toRingHom.comp (algebraMap (Coeff k) (relativeRing k m)) := by
  refine RingHom.ext fun a => ?_
  exact (chartPresentation_C (R := Coeff k) (n := 13) (familyIdeal k).subschemeι (chartIndex m) a).symm.trans
    ((relativeChart_apply k m (C a)).symm.trans
      (congrArg (relativeChart k m) (quotientChart_C k m a)))

end
end FanoThreefolds.PanelE.GenusNine.Existence
