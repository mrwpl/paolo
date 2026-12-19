import FanoThreefolds.RecognitionSections
import StacksFrontier.AlgebraicGeometry.Variety.SeparatingPointsTangentVectors.DegreeTwoComplete
import StacksFrontier.AlgebraicGeometry.ComponentMultiplicity.ZeroDimensional

open AlgebraicGeometry CategoryTheory MonoidalCategory
universe u
namespace FanoThreefolds

/-- The actual restriction of sections to a closed test scheme, linear over the original
field via its structure map. -/
noncomputable def recognitionRestriction {k : Type u} [Field k] {X Z : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (H : X.Modules) (r : Z ⟶ X) :
    globalSectionsOverField k s H →ₗ[k] globalSectionsOverField k (r ≫ s) ((Scheme.Modules.pullback r).obj H) where
  toFun := pullbackSectionTop r H
  map_add' := pullbackSectionTop_add r H
  map_smul' a x := by
    let act {Y : Scheme.{u}} (M : Y.Modules) (b : Γ(Y, ⊤)) (v : Γ(M, ⊤)) : Γ(M, ⊤) := b • v
    change pullbackSectionTop r H (act H (((Scheme.ΓSpecIso (.of k)).inv ≫ s.appLE ⊤ ⊤ _).hom a) x) =
      act ((Scheme.Modules.pullback r).obj H)
        (((Scheme.ΓSpecIso (.of k)).inv ≫ (r ≫ s).appLE ⊤ ⊤ _).hom a) (pullbackSectionTop r H x)
    simp only [appLE_top_top_eq_appTop]
    have key := pullbackSectionTop_smul r H (baseRingMap s a) (show Γ(H, ⊤) from x)
    rw [baseRingMap_comp (r ≫ s) s r rfl a] at key
    exact key

/-- The target of restriction to each length-two test has dimension two, including the
nonreduced tests. -/
theorem recognitionPairSectionRank {k : Type u} [Field k] {Z : Scheme.{u}}
    (t : Z ⟶ Spec (.of k)) [IsProper t] (L : Z.Modules) [Stacks.Ample.IsInvertibleModule Z L]
    (h : IsZeroDimensionalOfDegree t 2) : Module.finrank k (globalSectionsOverField k t L) = 2 := by
  letI : DiscreteTopology (Z : Type u) :=
    Stacks.AlgebraicGeometry.ComponentDegrees.discreteTopology_of_isProper_of_topologicalKrullDim_le_zero k t h.1
  letI : Stacks.SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2 L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).2 (inferInstanceAs (Stacks.Ample.IsInvertibleModule Z L))
  obtain ⟨e⟩ := Stacks.SheafOfModules.nonempty_iso_unit_of_discreteTopology Z L
  exact (finrank_globalSectionsOverField k t L).trans ((finrank_cohomologyOverField_eq_of_iso k t e 0).trans
    ((finrank_cohomologyOverField_zero_unit_eq_finrank_globalSections k t).trans h.2))

@[instance_reducible] noncomputable local instance recognitionKernelMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- At least three independent sections vanish on any degree-two test. Equality in
this bound is exactly separation of the test by the intrinsic polarization. -/
theorem recognitionPairKernel {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (ample : Scheme.Modules.IsAmple X H) (square : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
    (cube : selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 3) {Z : Scheme.{u}}
    (r : Z ⟶ X) [IsClosedImmersion r] (degree : IsZeroDimensionalOfDegree (r ≫ s) 2) :
    let V := LinearMap.ker (recognitionRestriction s H r)
    3 ≤ Module.finrank k V ∧ (Module.finrank k V = 3 ↔ Function.Surjective (pullbackSectionTop r H)) := by
  let f := recognitionRestriction s H r
  have dimX := recognitionSectionCount s hd H ample square cube
  have dimZ := recognitionPairSectionRank (r ≫ s) ((Scheme.Modules.pullback r).obj H) degree
  haveI := Module.finite_of_finrank_pos (R := k) (M := globalSectionsOverField k s H) (by omega)
  haveI := Module.finite_of_finrank_pos (R := k)
    (M := globalSectionsOverField k (r ≫ s) ((Scheme.Modules.pullback r).obj H)) (by omega)
  have total := f.finrank_range_add_finrank_ker
  have bound := Submodule.finrank_le (LinearMap.range f)
  change 3 ≤ Module.finrank k (LinearMap.ker f) ∧ (Module.finrank k (LinearMap.ker f) = 3 ↔ Function.Surjective f)
  refine ⟨by omega, ?_⟩
  constructor
  · intro small
    exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by omega))
  · intro surj
    rw [LinearMap.range_eq_top.mpr surj, finrank_top] at total
    omega
end FanoThreefolds
