import FanoThreefolds.QuadricsEquations
import FanoThreefolds.PanelBDegreeFiveEmbedding

/-! Independent degree-two equations vanishing on the image of a supplied morphism to projective six-space. -/

open CategoryTheory AlgebraicGeometry MonoidalCategory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open Stacks.ProjectiveSpace.Cohomology

universe u
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

namespace FanoThreefolds.PanelB

noncomputable abbrev degreeFiveTwist {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6)) (n : ℤ) : X.Modules :=
  (Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading k 6) n)

noncomputable def degreeFiveQuadricIdeal {k : Type u} [Field k] (F : polyGrading k 6 2) :
    (AlgebraicGeometry.Proj (polyGrading k 6)).IdealSheafData :=
  letI := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
    (polyGrading k 6) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 6) (2 : ℤ)
  zeroScheme _ (twistingSheaf (polyGrading k 6) (2 : ℤ))
    (degreeSection (polyGrading k 6) 2 F)

private noncomputable def ambientQuadricSection (k : Type u) [Field k] :
    polyGrading k 6 2 →ₗ[k]
      globalSectionsOverField k (projToSpecCoeff k 6) (twistingSheaf (polyGrading k 6) 2) where
  toFun F := degreeSection (polyGrading k 6) 2 F
  map_add' := degreeSection_add k 6 2
  map_smul' a F := by
    let P := AlgebraicGeometry.Proj (polyGrading k 6)
    let L : P.Modules := twistingSheaf (polyGrading k 6) (2 : ℤ)
    let act (b : Γ(P, ⊤)) (v : Γ(L, ⊤)) : Γ(L, ⊤) := b • v
    change degreeSection (polyGrading k 6) 2 (a • F) =
      act (((Scheme.ΓSpecIso (.of k)).inv ≫ (projToSpecCoeff k 6).appLE ⊤ ⊤ (by simp)).hom a)
        (degreeSection (polyGrading k 6) 2 F)
    rw [ΓSpecIso_inv_comp_appLE_hom_eq_coeffScalar]
    exact (degreeSection_smul k 6 2 a F).symm

theorem degreeFiveQuadricIdeal_le_ker_iff {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6)) (F : polyGrading k 6 2) :
    degreeFiveQuadricIdeal F ≤ j.ker ↔
      pullbackSectionTop j (twistingSheaf (polyGrading k 6) (2 : ℤ))
        (degreeSection (polyGrading k 6) 2 F) = 0 := by
  let P := AlgebraicGeometry.Proj (polyGrading k 6)
  let L : P.Modules := twistingSheaf (polyGrading k 6) 2
  letI : Stacks.Ample.IsInvertibleModule P L :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf _
      (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 6) 2
  let z := degreeSection (polyGrading k 6) 2 F
  have eq := pullbackGlobalSections_eq_pullbackSectionTop j L z
  have fac := (pullbackSection_eq_zero_iff_factorsThrough_zeroScheme P L z j).trans
    (factorsThrough_ideal_iff_ideal_le_ker (degreeFiveQuadricIdeal F) j)
  exact fac.symm.trans ⟨fun h => eq.symm.trans h, fun h => eq.trans h⟩

private theorem fiveIndependentInKernel {k : Type u} [Field k] {A B : Type*}
    [AddCommGroup A] [Module k A] [Module.Finite k A]
    [AddCommGroup B] [Module k B] [Module.Finite k B] (f : A →ₗ[k] B)
    (hA : Module.finrank k A = 28) (hB : Module.finrank k B ≤ 23) :
    ∃ v : Fin 5 → A, LinearIndependent k v ∧ ∀ i, f (v i) = 0 := by
  have ranks := f.finrank_range_add_finrank_ker
  have bound := Submodule.finrank_le (LinearMap.range f)
  obtain ⟨v, independent⟩ := exists_linearIndependent_of_le_finrank
    (show 5 ≤ Module.finrank k (LinearMap.ker f) by omega)
  exact ⟨fun i => (v i).1, independent.map' (LinearMap.ker f).subtype
    (LinearMap.ker f).ker_subtype, fun i => (v i).2⟩

/-- Conditional on a supplied map, all five equations contain its image scheme-theoretically. -/
theorem exists_five_quadric_equations {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6))
    [IsProper (j ≫ projToSpecCoeff k 6)]
    (count : Module.finrank k (globalSectionsOverField k (j ≫ projToSpecCoeff k 6)
      (degreeFiveTwist j 2)) ≤ 23) :
    ∃ v : Fin 5 → polyGrading k 6 2, LinearIndependent k v ∧
      ∀ i, degreeFiveQuadricIdeal (v i) ≤ j.ker := by
  classical
  let p := projToSpecCoeff k 6
  let P := AlgebraicGeometry.Proj (polyGrading k 6)
  let L : P.Modules := twistingSheaf (polyGrading k 6) (2 : ℤ)
  letI : Stacks.Ample.IsInvertibleModule P L :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf _
      (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 6) 2
  letI : Stacks.Ample.IsInvertibleModule X (degreeFiveTwist j 2) := isInvertible_pullbackObj j L
  letI : (degreeFiveTwist j 2).IsCoherent :=
    AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k (j ≫ p) _
  letI := recognitionSectionsFinite (j ≫ p) (degreeFiveTwist j 2)
  let ev : polyGrading k 6 2 →ₗ[k]
      globalSectionsOverField k (j ≫ p) (degreeFiveTwist j 2) :=
    (recognitionRestriction p L j).comp (ambientQuadricSection k)
  have sourceDim : Module.finrank k (polyGrading k 6 2) = 28 := by
    change Module.finrank k (MvPolynomial.homogeneousSubmodule (Fin 7) k 2) = 28
    rw [MvPolynomial.finrank_homogeneousSubmodule, Fintype.card_fin]
    decide
  letI : Module.Finite k (polyGrading k 6 2) := Module.finite_of_finrank_pos (R := k) (by omega)
  obtain ⟨v, independent, zero⟩ := fiveIndependentInKernel ev sourceDim count
  exact ⟨v, independent, fun i => (degreeFiveQuadricIdeal_le_ker_iff j (v i)).2 (zero i)⟩

@[instance_reducible] noncomputable local instance degreeFiveEquationMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- Integral powers of the supplied polarization agree with the actual polynomial twists
for any polarized map to polynomial projective space. -/
noncomputable def polynomialPullbackTwistPower {k : Type u} [Field k] {X : Scheme.{u}} {r : ℕ}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k r)) (H : X.Modules)
    [Stacks.Ample.IsInvertibleModule X H]
    (e : (Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading k r) 1) ≅ H) (n : ℤ) :
    (Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading k r) n) ≅
      Stacks.Ample.tensorPowModule X H n := by
  let A := polyGrading k r
  let L := twistingSheaf A 1
  letI : Stacks.Ample.IsInvertibleModule (AlgebraicGeometry.Proj A) L :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf A
      (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k r) 1
  letI : Stacks.Ample.IsInvertibleModule X ((Scheme.Modules.pullback j).obj L) := isInvertible_pullbackObj j L
  exact (Scheme.Modules.pullback j).mapIso
      (Stacks.AlgebraicGeometry.ProjTwistPowers.tensorPowModuleIsoTwistingSheaf A
        (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin (r+1)) k) n).symm ≪≫
    Stacks.AlgebraicGeometry.HyperplaneTwistSequence.pullbackTensorPowModuleIntIso j L n ≪≫
    Stacks.AlgebraicGeometry.HyperplaneTwistSequence.tensorPowModuleIsoOfIsoInt X _ H e n

/-- Five independent quadrics vanish scheme-theoretically on the complete embedding of
each primitive polarized threefold of degree five. -/
theorem primitiveDegreeFive_embedding_fiveQuadrics {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (hH : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H)
    (ample : Scheme.Modules.IsAmple X H) (sq : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
    (degree : selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 5)
    (primitive : Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H hH))) :
    Module.finrank k (globalSectionsOverField k s H) = 7 ∧ PolarizationVeryAmple s H ∧
    ∃ j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6), IsClosedImmersion j ∧
      j ≫ projToSpecCoeff k 6 = s ∧ Nonempty (degreeFiveTwist j 1 ≅ H) ∧
      Function.Bijective (pullbackSectionTop j (twistingSheaf (polyGrading k 6) 1)) ∧
      ∃ v : Fin 5 → polyGrading k 6 2, LinearIndependent k v ∧
        ∀ i, degreeFiveQuadricIdeal (v i) ≤ j.ker := by
  obtain ⟨j, closed, triangle, ⟨e⟩, complete⟩ := degreeFiveCompleteEmbeddingStatement_proved
    k X s hd H hH ample sq degree primitive
  refine ⟨degreeFiveSectionCount s hd H ample sq degree,
    ⟨6, j, closed, triangle, ⟨e⟩⟩, j, closed, triangle, ⟨e⟩, complete, ?_⟩
  letI : IsProper (j ≫ projToSpecCoeff k 6) := by rw [triangle]; infer_instance
  apply exists_five_quadric_equations j
  rw [triangle]
  have dims := (indexTwoHilbertStatement_proved k X s hd H ample sq).2.2.2
  rw [degree] at dims
  have eq : Module.finrank k (globalSectionsOverField k s (degreeFiveTwist j 2)) =
      Module.finrank k (globalSectionsOverField k s (Stacks.Ample.tensorPowModule X H 2)) := by
    rw [finrank_globalSectionsOverField, finrank_globalSectionsOverField]
    exact finrank_cohomologyOverField_eq_of_iso k s (polynomialPullbackTwistPower j H e 2) 0
  omega

end FanoThreefolds.PanelB
