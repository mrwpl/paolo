import FanoThreefolds.QuadricsNumerics
import StacksFrontier.AlgebraicGeometry.ProjTwistPowers.Basic
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.HyperplaneTwistSequence
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.TwistSectionsAreForms
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.CoefficientScalars
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeFactorization

open CategoryTheory AlgebraicGeometry
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open Stacks.ProjectiveSpace.Cohomology

universe u
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

namespace FanoThreefolds

set_option maxHeartbeats 1200000

private noncomputable def ambientQuadricSection (k : Type u) [Field k] :
    polyGrading k 5 2 →ₗ[k]
      globalSectionsOverField k (projToSpecCoeff k 5) (twistingSheaf (polyGrading k 5) 2) where
  toFun F := degreeSection (polyGrading k 5) 2 F
  map_add' := degreeSection_add k 5 2
  map_smul' a F := by
    let P := AlgebraicGeometry.Proj (polyGrading k 5)
    let L : P.Modules := twistingSheaf (polyGrading k 5) (2 : ℤ)
    let act (b : Γ(P, ⊤)) (v : Γ(L, ⊤)) : Γ(L, ⊤) := b • v
    change degreeSection (polyGrading k 5) 2 (a • F) =
      act (((Scheme.ΓSpecIso (.of k)).inv ≫ (projToSpecCoeff k 5).appLE ⊤ ⊤ (by simp)).hom a)
        (degreeSection (polyGrading k 5) 2 F)
    rw [ΓSpecIso_inv_comp_appLE_hom_eq_coeffScalar]
    exact (degreeSection_smul k 5 2 a F).symm

/-- The homogeneous section vanishes on the supplied source exactly when its
ideal is contained in the kernel sheaf. -/
theorem quadricIdeal_le_ker_iff {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 5)) (F : polyGrading k 5 2) :
    quadricIdeal k F ≤ j.ker ↔ pullbackSectionTop j (twistingSheaf (polyGrading k 5) (2 : ℤ))
      (degreeSection (polyGrading k 5) 2 F) = 0 := by
  let P := AlgebraicGeometry.Proj (polyGrading k 5)
  let L : P.Modules := twistingSheaf (polyGrading k 5) 2
  letI : Stacks.Ample.IsInvertibleModule P L :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf _
      (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 5) 2
  let z := degreeSection (polyGrading k 5) 2 F
  have eq := pullbackGlobalSections_eq_pullbackSectionTop j L z
  have fac := (pullbackSection_eq_zero_iff_factorsThrough_zeroScheme P L z j).trans
    (factorsThrough_ideal_iff_ideal_le_ker (quadricIdeal k F) j)
  exact fac.symm.trans ⟨fun h => eq.symm.trans h, fun h => eq.trans h⟩

private theorem twoIndependentInKernel {k : Type u} [Field k] {A B : Type*}
    [AddCommGroup A] [Module k A] [Module.Finite k A]
    [AddCommGroup B] [Module k B] [Module.Finite k B] (f : A →ₗ[k] B)
    (hA : Module.finrank k A = 21) (hB : Module.finrank k B ≤ 19) :
    ∃ v : Fin 2 → A, LinearIndependent k v ∧ ∀ i, f (v i) = 0 := by
  have ranks := f.finrank_range_add_finrank_ker
  have bound := Submodule.finrank_le (LinearMap.range f)
  obtain ⟨v, independent⟩ := exists_linearIndependent_of_le_finrank
    (show 2 ≤ Module.finrank k (LinearMap.ker f) by omega)
  exact ⟨fun i => (v i).1, independent.map' (LinearMap.ker f).subtype
    (LinearMap.ker f).ker_subtype, fun i => (v i).2⟩

/-- A bound of nineteen on the quadratic sections gives two independent homogeneous
quadrics whose actual zero schemes contain the supplied image scheme-theoretically. -/
theorem exists_two_quadric_equations {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 5))
    [IsProper (j ≫ projToSpecCoeff k 5)]
    (count : Module.finrank k (globalSectionsOverField k (j ≫ projToSpecCoeff k 5)
      (quadricsTwist j 2)) ≤ 19) :
    ∃ v : Fin 2 → polyGrading k 5 2, LinearIndependent k v ∧
      ∀ i, quadricIdeal k (v i) ≤ j.ker := by
  classical
  let p := projToSpecCoeff k 5
  let P := AlgebraicGeometry.Proj (polyGrading k 5)
  let H : P.Modules := twistingSheaf (polyGrading k 5) (2 : ℤ)
  letI : Stacks.Ample.IsInvertibleModule P H :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf _
      (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 5) 2
  letI : Stacks.Ample.IsInvertibleModule X (quadricsTwist j 2) := isInvertible_pullbackObj j H
  letI : (quadricsTwist j 2).IsCoherent :=
    AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k (j ≫ p) _
  letI := recognitionSectionsFinite (j ≫ p) (quadricsTwist j 2)
  let ev : polyGrading k 5 2 →ₗ[k] globalSectionsOverField k (j ≫ p) (quadricsTwist j 2) :=
    (recognitionRestriction p H j).comp (ambientQuadricSection k)
  have sourceDim : Module.finrank k (polyGrading k 5 2) = 21 := by
    change Module.finrank k (MvPolynomial.homogeneousSubmodule (Fin 6) k 2) = 21
    rw [MvPolynomial.finrank_homogeneousSubmodule, Fintype.card_fin]
    decide
  letI : Module.Finite k (polyGrading k 5 2) := Module.finite_of_finrank_pos (R := k) (by omega)
  obtain ⟨v,ind,zero⟩ := twoIndependentInKernel ev sourceDim count
  exact ⟨v,ind, fun i => (quadricIdeal_le_ker_iff j (v i)).2 (zero i)⟩

@[instance_reducible] noncomputable local instance quadricsEquationMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- All ambient twists restrict to the integral powers of the given polarization. -/
noncomputable def quadricsTwistIsoPower {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 5)) (H : X.Modules)
    [Stacks.Ample.IsInvertibleModule X H] (e : quadricsTwist j 1 ≅ H) (n : ℤ) :
    quadricsTwist j n ≅ Stacks.Ample.tensorPowModule X H n := by
  let A := polyGrading k 5
  let P := AlgebraicGeometry.Proj A
  let L := twistingSheaf A 1
  letI : Stacks.Ample.IsInvertibleModule P L :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf A
      (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 5) 1
  letI : Stacks.Ample.IsInvertibleModule X ((Scheme.Modules.pullback j).obj L) := isInvertible_pullbackObj j L
  exact (Scheme.Modules.pullback j).mapIso
      (Stacks.AlgebraicGeometry.ProjTwistPowers.tensorPowModuleIsoTwistingSheaf A
        (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 6) k) n).symm ≪≫
    Stacks.AlgebraicGeometry.HyperplaneTwistSequence.pullbackTensorPowModuleIntIso j L n ≪≫
    Stacks.AlgebraicGeometry.HyperplaneTwistSequence.tensorPowModuleIsoOfIsoInt X _ H e n

open MonoidalCategory in
/-- Every morphism into polynomial five-space that induces the degree-four
polarization has two independent quadratic equations in its scheme-theoretic kernel. -/
theorem degreeFour_two_equations_of_polarized_map {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (ample : Scheme.Modules.IsAmple X H) (sq : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
    (degree : selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 4)
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 5)) (triangle : j ≫ projToSpecCoeff k 5 = s)
    (e : quadricsTwist j 1 ≅ H) :
    ∃ v : Fin 2 → polyGrading k 5 2, LinearIndependent k v ∧
      ∀ i, quadricIdeal k (v i) ≤ j.ker := by
  letI : IsProper (j ≫ projToSpecCoeff k 5) := triangle ▸ (inferInstance : IsProper s)
  apply exists_two_quadric_equations j
  rw [triangle]
  have dims := (indexTwoHilbertStatement_proved k X s hd H ample sq).2.2.2
  rw [degree] at dims
  have eq : Module.finrank k (globalSectionsOverField k s (quadricsTwist j 2)) =
      Module.finrank k (globalSectionsOverField k s (Stacks.Ample.tensorPowModule X H 2)) := by
    rw [finrank_globalSectionsOverField, finrank_globalSectionsOverField]
    exact finrank_cohomologyOverField_eq_of_iso k s (quadricsTwistIsoPower j H e 2) 0
  omega

end FanoThreefolds
