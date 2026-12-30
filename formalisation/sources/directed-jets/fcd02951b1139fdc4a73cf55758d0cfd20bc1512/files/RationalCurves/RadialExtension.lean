import RationalCurves.ConeEulerLine
import RationalCurves.OnRegularLocus

/-! Pulling the lifted sequence back to the distinguished section, over
the open on which the quotient V is locally free. Both maps are fixed. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Cone
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  {N δ : ℕ} {e : ProjectiveEmbedding K X N} (E : EmbeddingEquations K e δ)
  [Smooth (overField K X)] {V : X.Modules} (i : V ⟶ Tangent.fields (overField K X))
  (U : X.Opens)

abbrev extension := (Scheme.Modules.pullback (U.ι ≫ seed E)).obj (upstairs E i)

def restrictedSequence := (ShortComplex.kernelSequence (projection E i)).map
  (Scheme.Modules.pullback (U.ι ≫ seed E))

def radialAt : (restrictedSequence E i U).X₁ ≅ SheafOfModules.unit U.toScheme.ringCatSheaf :=
  (Scheme.Modules.pullback (U.ι ≫ seed E)).mapIso (radialLine E i) ≪≫ pullbackUnitIso _

def fibreAt : (restrictedSequence E i U).X₃ ≅ (Scheme.Modules.pullback U.ι).obj V :=
  (pullbackComp (U.ι ≫ seed E) (π₂ E) ≪≫ pullbackCongr
    (show (U.ι ≫ seed E) ≫ π₂ E = U.ι by rw [Category.assoc, seed_right, Category.comp_id])).app V

def radialInclusion : SheafOfModules.unit U.toScheme.ringCatSheaf ⟶ extension E i U :=
  (radialAt E i U).inv ≫ (restrictedSequence E i U).f

def restrictedProjection : extension E i U ⟶ (Scheme.Modules.pullback U.ι).obj V :=
  (restrictedSequence E i U).g ≫ (fibreAt E i U).hom

theorem compose_zero : radialInclusion E i U ≫ restrictedProjection E i U = 0 := by
  rw [radialInclusion, restrictedProjection, Category.assoc,
    ShortComplex.zero_assoc, zero_comp, comp_zero]

def onRegular : ShortComplex U.toScheme.Modules :=
  ShortComplex.mk _ _ (compose_zero E i U)

theorem extension_exact [((Scheme.Modules.pullback U.ι).obj V).IsLocallyFree]
    [((Scheme.Modules.pullback U.ι).obj V).IsFiniteType] :
    (onRegular E i U).ShortExact := by
  have h : (restrictedSequence E i U).ShortExact :=
    Tangent.section_exact (π₂ E) (seed E) (seed_right E) V U
      (ShortComplex.kernelSequence (projection E i)) (Iso.refl _) (radial_sequence E i)
  let u : (restrictedSequence E i U) ≅ (onRegular E i U) :=
    ShortComplex.isoMk (radialAt E i U) (Iso.refl (extension E i U)) (fibreAt E i U)
      (by
        change (radialAt E i U).hom ≫ (radialAt E i U).inv ≫ (restrictedSequence E i U).f =
          (restrictedSequence E i U).f ≫ 𝟙 _
        rw [Iso.hom_inv_id_assoc, Category.comp_id])
      (by
        change 𝟙 _ ≫ restrictedProjection E i U = _
        rw [Category.id_comp]
        rfl)
  exact ShortComplex.shortExact_of_iso u h

end
end RationalCurves.Cone
