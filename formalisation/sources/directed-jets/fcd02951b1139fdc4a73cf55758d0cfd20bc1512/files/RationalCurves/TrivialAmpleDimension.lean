import RationalCurves.CutSectionDegree
import MiyaokaMori.AlgebraicGeometry.Modules.ExtendSectionAcrossBasicOpen
import MiyaokaMori.AlgebraicGeometry.Modules.LineBundle.NonvanishingLocusIsoInvariant

/-! A trivial ample line on a projective integral scheme forces
dimension zero. This supplies nonempty cuts without smoothness. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory AlgebraicGeometry
universe u
namespace RationalCurves.Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 3600

variable (K : Type u) [Field K] [IsAlgClosed K] {X : Scheme.{u}}
  [X.Over (Spec (CommRingCat.of K))] [IsNoetherian X]
variable [IsIntegral X]

theorem scalars_bijective (hp : IsProjectiveOver K X) :
    Function.Bijective (scalarMap K (X := X)) := by
  let O : X.Modules := 𝟙_ X.Modules
  letI : Algebra K Γ(X,⊤) := (scalarMap K (X := X)).toAlgebra
  let e : sheafCohomology X O 0 ≃ₗ[K] Γ(X,⊤) :=
    { (sheafCohomologyZeroEquiv O).toAddEquiv with
      map_smul' := by
        intro r s
        change sheafCohomologyZeroEquiv O (r • s) = r • (show Γ(X,⊤) from sheafCohomologyZeroEquiv O s)
        rw [sheafCohomologyZeroEquiv_smulOver,Algebra.smul_def]
        rfl }
  have : O.IsCoherent := coherent_unit
  have := finite K hp O
  have := Module.Finite.equiv e
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := Γ(X,⊤))

def trivial_power {L : X.Modules} (e : L ≅ SheafOfModules.unit X.ringCatSheaf) :
    (n : ℕ) → tensorPow L n ≅ SheafOfModules.unit X.ringCatSheaf
  | 0 => Iso.refl _
  | n+1 => tensorCongrLeftIso (trivial_power e n) L ≪≫ unitTensorLeftIso L ≪≫ e

theorem affine_chart (hp : IsProjectiveOver K X) (L : X.Modules)
    [L.IsLineBundle] (ha : IsAmple L) (e : L ≅ SheafOfModules.unit X.ringCatSheaf) :
    IsAffineOpen (⊤ : X.Opens) := by
  obtain ⟨m,_,s,hx,hf⟩ := ha.2 (genericPoint X)
  let t := trivial_power e m
  let r : Γ(X,⊤) := t.hom.app ⊤ s
  have e1 : X.basicOpen r = (tensorPow L m).nonvanishingLocus s :=
    (nonvanishingLocus_unit_eq_basicOpen r).symm.trans (nonvanishingLocus_iso t s)
  rw [← e1] at hx hf
  obtain ⟨a,ha⟩ := (scalars_bijective K hp).2 r
  have hn : a ≠ 0 := by
    intro hz
    rw [← ha,hz,map_zero,Scheme.basicOpen_zero] at hx
    exact hx
  have hu : IsUnit r := ha ▸ (isUnit_iff_ne_zero.mpr hn).map (scalarMap K (X := X))
  rwa [X.basicOpen_of_isUnit hu] at hf

theorem trivial_small (hp : IsProjectiveOver K X) (L : X.Modules)
    [L.IsLineBundle] (ha : IsAmple L) (e : L ≅ SheafOfModules.unit X.ringCatSheaf) :
    topologicalKrullDim X ≤ 0 := by
  let q := (RingEquiv.ofBijective _ (scalars_bijective K hp)).toCommRingCatIso
  let a := (affine_chart K hp L ha e).isoSpec ≪≫ Scheme.Spec.mapIso q.op
  have hX : Subsingleton X := by
    refine ⟨fun x y => ?_⟩
    let u : (⊤ : X.Opens).toScheme := ⟨x,trivial⟩
    let v : (⊤ : X.Opens).toScheme := ⟨y,trivial⟩
    have h : u = v := a.hom.isClosedEmbedding.injective (@Subsingleton.elim (PrimeSpectrum K) inferInstance (a.hom u) (a.hom v))
    exact congrArg (fun z : (⊤ : X.Opens).toScheme => z.1) h
  rw [← krullDim_eq_topologicalKrullDim]
  exact Order.krullDim_nonpos_of_subsingleton

end
end RationalCurves.Positivity
