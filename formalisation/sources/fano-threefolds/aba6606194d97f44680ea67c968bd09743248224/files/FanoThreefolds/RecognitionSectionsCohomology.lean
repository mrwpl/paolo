import FanoThreefolds.RecognitionProposal
import MMP.AlgebraicGeometry.Vanishing.AkizukiNakano
import StacksFrontier.AlgebraicGeometry.Curves.LargeDegreeVanishing
import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.DualizingExtensionGeneral
import StacksFrontier.AlgebraicGeometry.Duality.CohomologyHypercohomology
import StacksFrontier.AlgebraicGeometry.EulerCharIso.Basic

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped Stacks.SmallDerivedModel

universe u
namespace FanoThreefolds

@[instance_reducible] noncomputable local instance recognitionSectionsCohomologyMonoidal
    (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))

private noncomputable abbrev derivedGroup (F : X.Modules) (q : ℤ) :=
  Stacks.Duality.derivedCohomologyOverField s ((DerivedCategory.singleFunctor X.Modules 0).obj F) q

private noncomputable def derivedGroupIso {F G : X.Modules} (e : F ≅ G) (q : ℤ) :
    derivedGroup s F q ≅ derivedGroup s G q :=
  (derivedGlobalSectionsOver s ⋙ DerivedCategory.homologyFunctor (ModuleCat.{u} k) q).mapIso
    ((DerivedCategory.singleFunctor X.Modules 0).mapIso e)

/-- Coherent proper cohomology gives finite dimension for the actual global section space. -/
theorem recognitionSectionsFinite [IsProper s] (L : X.Modules) [L.IsCoherent] :
    FiniteDimensional k (globalSectionsOverField k s L) := by
  letI := finiteDimensional_cohomologyOverField_of_isProper k s L 0
  let e := (cohomologyOverFieldZeroIso k s L).toLinearEquiv
  exact FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective

/-- A proper integral variety has one-dimensional constants over its algebraically closed
ground field. -/
theorem recognitionConstantRank [IsAlgClosed k] [IsProper s] [IsIntegral X] :
    Module.finrank k (cohomologyOverField k s (SheafOfModules.unit X.ringCatSheaf) 0) = 1 :=
  (finrank_cohomologyOverField_zero_unit_eq_finrank_globalSections k s).trans
    (finrank_globalSections_eq_one k s)

variable [IsProjectiveVariety k s] [Smooth s] (hd : topologicalKrullDim X = 3)

include hd in
/-- The zero-form case of Akizuki–Nakano kills the dual of an ample line bundle below the
dimension, including negative derived degrees. -/
private theorem negativeKodaira [CharZero k] (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]
    (ample : Stacks.Ample.IsAmple X L) (q : ℤ) (hq : q < 3) :
    Subsingleton (derivedGroup s (sheafDual L) q) := by
  have vanish := MMP.Mori.subsingleton_derivedCohomologyOverField_exteriorPower_tensor_dualSheaf_of_isAmple
    s ((MMP.Mori.isSmoothScheme_iff s).2 inferInstance) 3 hd L ample 0 q (by simpa using hq)
  let formsZero : Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials s) 0 ≅
      SheafOfModules.unit X.ringCatSheaf :=
    (SheafOfModules.algebras _ (Scheme.Hom.relativeDifferentials s)).exteriorPieceZeroIsoUnit
  let tensor := Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf
  let e := (tensor.mapIso formsZero).app (sheafDual L) ≪≫
    Stacks.SheafOfModules.Invertible.tensorProductLeftUnitor X.presheaf X.ringCatSheaf.2 _
  exact ((derivedGroupIso s e q).toLinearEquiv.toEquiv.subsingleton_congr).mp vanish

include hd in
/-- In dimension three the only possible cohomology of the inverse of an ample line
bundle occurs in degree three. -/
theorem recognitionNegativeCohomology [CharZero k] (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]
    (ample : Stacks.Ample.IsAmple X L) {G : X.Modules} (eG : G ≅ sheafDual L)
    (q : ℕ) (hq : q ≠ 3) : Subsingleton (cohomologyOverField k s G q) := by
  rcases lt_or_gt_of_ne hq with below | above
  · apply (Stacks.Duality.cohomologyOverFieldLinearEquivDerivedCohomologyOverField k s G q).toEquiv.subsingleton_congr.mpr
    apply (derivedGroupIso s eG q).toLinearEquiv.toEquiv.subsingleton_congr.mpr
    exact negativeKodaira s hd L ample q (by exact_mod_cast below)
  · exact ModuleCat.subsingleton_of_isZero
      (isZero_cohomologyOverField_of_topologicalKrullDim_le' k s G hd.le above)

include hd in
/-- Serre duality compares the dimension of top cohomology of a dual line bundle with
the dimension of actual degree-zero cohomology of its canonical twist. -/
theorem recognitionSerreTopRank (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]
    {G N : X.Modules} (eG : G ≅ sheafDual L) (eN : canonicalBundle s ⊗ L ≅ N) :
    Module.finrank k (cohomologyOverField k s G 3) =
      Module.finrank k (cohomologyOverField k s N 0) := by
  letI : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} L :=
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree L 1
  obtain ⟨e⟩ := MMP.Mori.nonempty_linearEquiv_dual_exteriorPower_tensor s
    ((MMP.Mori.isSmoothScheme_iff s).2 inferInstance) 3 hd L (3 : ℤ)
  have dualRank : Module.finrank k (derivedGroup s (sheafDual L) 3) =
      Module.finrank k (derivedGroup s (canonicalBundle s ⊗ L) 0) :=
    e.finrank_eq.trans Subspace.dual_finrank_eq
  exact (Stacks.Duality.cohomologyOverFieldLinearEquivDerivedCohomologyOverField k s G 3).finrank_eq.trans
    (((derivedGroupIso s eG 3).toLinearEquiv.finrank_eq).trans
      (dualRank.trans (((derivedGroupIso s eN 0).toLinearEquiv.finrank_eq).trans
        (Stacks.Duality.cohomologyOverFieldLinearEquivDerivedCohomologyOverField k s N 0).finrank_eq.symm)))

include hd in
/-- A canonical twist by an ample line bundle has vanishing ordinary cohomology in every
positive degree. -/
theorem recognitionCanonicalTwistVanishing [CharZero k]
    (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] (ample : Stacks.Ample.IsAmple X L)
    {N : X.Modules} (eN : canonicalBundle s ⊗ L ≅ N) (q : ℕ) (hq : 0 < q) :
    Subsingleton (cohomologyOverField k s N q) := by
  have hv := negativeKodaira s hd L ample (3 - (q : ℤ)) (by omega)
  have hs := (MMP.Mori.subsingleton_dual_iff_subsingleton_exteriorPower_tensor s
    ((MMP.Mori.isSmoothScheme_iff s).2 inferInstance) 3 hd L (3 - (q : ℤ))).mp hv
  have eq : (3 : ℤ) - (3 - (q : ℤ)) = (q : ℤ) := by omega
  change Subsingleton (derivedGroup s (canonicalBundle s ⊗ L) ((3 : ℤ) - (3 - (q : ℤ)))) at hs
  rw [eq] at hs
  exact (Stacks.Duality.cohomologyOverFieldLinearEquivDerivedCohomologyOverField k s N q).toEquiv.subsingleton_congr.mpr
    ((derivedGroupIso s eN q).toLinearEquiv.toEquiv.subsingleton_congr.mp hs)

omit [IsProjectiveVariety k s] [Smooth s] in
/-- Concentrating the usual alternating sum in one degree calculates the actual Euler
characteristic of a proper coherent sheaf. -/
theorem recognitionEulerSingle [IsProper s] (F : X.Modules) [F.IsCoherent] (a : ℕ)
    (hv : ∀ q : ℕ, q ≠ a → Subsingleton (cohomologyOverField k s F q)) :
    eulerCharacteristic k s F =
      (-1 : ℤ) ^ a * (Module.finrank k (cohomologyOverField k s F a) : ℤ) := by
  rw [eulerCharacteristic_eq_finsum]
  apply finsum_eq_single _ a
  intro q hq
  letI := hv q hq
  simp only [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]

include hd in
/-- The Euler characteristic of an inverse ample sheaf equals minus the number
of sections of the corresponding canonical twist. -/
theorem recognitionEulerNegativeDual [CharZero k] (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]
    (ample : Stacks.Ample.IsAmple X L) {G N : X.Modules} [G.IsCoherent]
    (eG : G ≅ sheafDual L) (eN : canonicalBundle s ⊗ L ≅ N) :
    eulerCharacteristic k s G = -(Module.finrank k (cohomologyOverField k s N 0) : ℤ) := by
  rw [recognitionEulerSingle s G 3 (recognitionNegativeCohomology s hd L ample eG),
    recognitionSerreTopRank s hd L eG eN]
  norm_num

end FanoThreefolds
