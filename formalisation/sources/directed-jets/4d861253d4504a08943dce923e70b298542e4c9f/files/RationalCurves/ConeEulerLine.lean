import RationalCurves.LiftedDistribution
import RationalCurves.PuncturedLine
import MiyaokaMori.AlgebraicGeometry.Modules.Pullback.ModulesPullbackMonoidal
import MiyaokaMori.AlgebraicGeometry.Modules.Differentials.RelativeTangentPullbackIso
import MiyaokaMori.AlgebraicGeometry.Modules.EulerSectionNowhereVanishing

/-! Triviality of the vertical line and the lifted distribution sequence.
The coordinate normalization of a generator is a separate calculation.
The transport along the torsor uses the first-term argument of
MiyaokaMori.Paper.S2WeightedJets.Cone.TangentSequence (Apache-2.0). -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Cone
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  {N δ : ℕ} {e : ProjectiveEmbedding K X N} (E : EmbeddingEquations K e δ)

theorem vertical_trivial :
    Nonempty (Tangent.fields (τ E) ≅ SheafOfModules.unit (punctured E).ringCatSheaf) := by
  obtain ⟨a, ha⟩ := torsor E
  obtain ⟨u⟩ := eulerVectorField_trivializes_punctured (torsorLine e)
  obtain ⟨w⟩ := relativeTangent_pullback_of_isIso a.hom
    ((Scheme.totalSpacePunctured (torsorLine e)).ι ≫ (Scheme.totalSpace (torsorLine e)).hom)
  exact ⟨dualSheafIsoOld (Omega (τ E)) ≪≫ relativeTangent_congr ha.symm ≪≫ w.symm ≪≫
    (Scheme.Modules.pullback a.hom).mapIso u.symm ≪≫ pullbackUnitIso a.hom⟩

variable [Smooth (overField K X)] {V : X.Modules} (i : V ⟶ Tangent.fields (overField K X))

abbrev upstairs := Tangent.lifted (overField K X) (overField K X) (τ E) i

abbrev projection : upstairs E i ⟶ (Scheme.Modules.pullback (π₂ E)).obj V :=
  Tangent.onto (overField K X) (overField K X) (τ E) i

theorem smooth_τ : Smooth (τ E) :=
  have := projection_smooth E
  SmoothOfRelativeDimension.smooth 1 (τ E)

theorem radial_sequence : (ShortComplex.kernelSequence (projection E i)).ShortExact :=
  have := smooth_τ E
  Tangent.lifted_exact _ _ _ _

def radialLine : kernel (projection E i) ≅ SheafOfModules.unit (punctured E).ringCatSheaf :=
  have := smooth_τ E
  Tangent.liftedVertical _ _ _ _ ≪≫ (vertical_trivial E).some

theorem lifted_kernel [V.IsQuasicoherent] [Mono i] :
    Nonempty (upstairs E i ≅ kernel
      (Tangent.dRel (overField K X) (overField K X) (τ E) ≫
        (Scheme.Modules.pullback (π₂ E)).map (cokernel.π i))) :=
  have := smooth_τ E
  ⟨Tangent.kernelIso _ _ _ _⟩

end
end RationalCurves.Cone
