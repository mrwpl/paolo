import RationalCurves.JetAlgebra.AffineJetConstructible
import RationalCurves.SpecializeAffineBase

/-! The actual affine jet ring and its original field map, named for the
geometric realisation step. These are abbreviations/maps on the already
used BasedJetAlgebra, not a surrogate jet model. Finite type over the
original field follows from the actual finite-presentation result and
finite type of the actual affine curve chart. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1100000
variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)
  (V : C.toScheme.affineOpens) (k : ℕ)

abbrev fullAffineJetRing :=
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  BasedJetAlgebra (relativeJetScheme.augmentation (fullTwistedCone X C f)
    (fullConeSection X C f) (fullConeSection_over X C f) V.1) k

def fullAffineJetBaseMap : Γ(C.toScheme,V.1) →+* fullAffineJetRing X C f V k :=
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  algebraMap Γ(C.toScheme,V.1) (fullAffineJetRing X C f V k)

def fullAffineJetFieldMap : K →+* fullAffineJetRing X C f V k :=
  (fullAffineJetBaseMap X C f V k).comp (Cone.fieldOn K V.1)

include V in
theorem fullAffineJetFieldMap_finiteType (U : X.toScheme.affineOpens)
    (hf : V.1 ≤ f ⁻¹ᵁ U.1) {a : Γ(fullConeLine X,U.1)} (ha : IsFrame (fullConeLine X) U.1 a) :
    (fullAffineJetFieldMap X C f V k).FiniteType := by
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  letI : Algebra.FinitePresentation Γ(C.toScheme,V.1) (fullAffineJetRing X C f V k) :=
    fullAffineJet_finitePresentation X C f U V hf ha k
  letI : Algebra.FiniteType Γ(C.toScheme,V.1) (fullAffineJetRing X C f V k) :=
    Algebra.FiniteType.of_finitePresentation
  have hbase : (fullAffineJetBaseMap X C f V k).FiniteType :=
    RingHom.finiteType_algebraMap.mpr inferInstance
  exact hbase.comp (RationalCurves.Specialize.finite (Y := C.toScheme) (A := V.1) V.2 K)

end
end RationalCurves.JetAlgebra
