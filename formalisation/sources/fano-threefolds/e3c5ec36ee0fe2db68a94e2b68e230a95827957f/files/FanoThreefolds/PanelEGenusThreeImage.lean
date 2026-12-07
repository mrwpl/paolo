import FanoThreefolds.DoubleSolidCanonical
import FanoThreefolds.PanelEImageGeometry
import FanoThreefolds.QuadricsImageIdentification
import StacksFrontier.AlgebraicGeometry.Morphisms.Dominant.StructureSheafMono
import StacksFrontier.AlgebraicGeometry.FiniteDirectImageCoherent.Basic
import FanoThreefolds.PanelEQuartic
import FanoThreefolds.PanelEDoubleQuadricTarget
import FanoThreefolds.RecognitionGeometryImage
import FanoThreefolds.PanelEAssembly
import FanoThreefolds.PanelEAnticanonicalSectionCurve

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open Stacks.Ample (tensorPowModule)
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)

universe u

namespace FanoThreefolds.PanelE

@[instance_reducible] noncomputable local instance finiteImageTensor (S : Scheme.{u}) :
    MonoidalCategory S.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal S.sheaf.obj S.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A coherent subsheaf with the same eventual Euler characteristics as its ambient
sheaf is the entire sheaf. Serre vanishing gives equality of the dimensions of the
twisted section spaces, and eventual generation makes the inclusion surjective. -/
theorem isIso_of_mono_of_eventual_twistEuler_eq {k : Type u} [Field k] {Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) [IsProper p] (L : Y.Modules) [Stacks.Ample.IsInvertibleModule Y L]
    (ample : Scheme.Modules.IsAmple Y L) {F G : Y.Modules} [F.IsCoherent] [G.IsCoherent]
    (φ : F ⟶ G) [Mono φ] (bound : ℕ) (eqn : ∀ n : ℕ, bound ≤ n →
      let E := tensorPowModule Y L (n : ℤ)
      letI : E.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k p E
      letI : (F ⊗ E : Y.Modules).IsCoherent := AlgebraicGeometry.SheafOfModules.tensorSheaf_isCoherent Y.toRingedSpace F E
      letI : (G ⊗ E : Y.Modules).IsCoherent := AlgebraicGeometry.SheafOfModules.tensorSheaf_isCoherent Y.toRingedSpace G E
      eulerCharacteristic k p (F ⊗ E) = eulerCharacteristic k p (G ⊗ E)) : IsIso φ := by
  classical
  have am := Stacks.PowerFamilyBridge.isAmple_of_modulesIsAmple Y L ample
  obtain ⟨a, gen⟩ := Stacks.AmpleLocalGeneration.isEventuallyGloballyGenerated_of_isAmple L am G
    (isQuasicoherent_of_isCoherent G) (_root_.SheafOfModules.IsCoherent.isFiniteType (M := G))
  obtain ⟨b, vanishF⟩ := Stacks.AlgebraicGeometry.ProperAmpleCohomology.exists_isZero_Hgroup_tensorPowTwist p F L am
  obtain ⟨c, vanishG⟩ := Stacks.AlgebraicGeometry.ProperAmpleCohomology.exists_isZero_Hgroup_tensorPowTwist p G L am
  let n := max bound (max a.toNat (max b c))
  let E := tensorPowModule Y L (n : ℤ)
  letI : Stacks.Ample.IsInvertibleModule Y E := Stacks.Ample.isInvertibleModule_tensorPowModule Y L _
  letI : E.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k p E
  let T := (Stacks.SheafOfModules.Tensor.sheafTensor Y.sheaf).flip.obj E
  letI : T.IsEquivalence := Stacks.RelativeVeryAmple.isEquivalence_tensorRightFunctor_of_isInvertibleModule Y E
  letI : T.ReflectsIsomorphisms := reflectsIsomorphisms_of_full_and_faithful T
  let U := T.obj F
  let V := T.obj G
  letI : U.IsCoherent := AlgebraicGeometry.SheafOfModules.tensorSheaf_isCoherent Y.toRingedSpace F E
  letI : V.IsCoherent := AlgebraicGeometry.SheafOfModules.tensorSheaf_isCoherent Y.toRingedSpace G E
  have left := finsum_alternating_finrank_cohomologyOverField_eq_finrank_zero k p U
    (fun q hq => (isZero_cohomologyOverField_iff_isZero_hgroup k p U q).2 (vanishF n q (by dsimp [n]; omega) hq))
  have right := finsum_alternating_finrank_cohomologyOverField_eq_finrank_zero k p V
    (fun q hq => (isZero_cohomologyOverField_iff_isZero_hgroup k p V q).2 (vanishG n q (by dsimp [n]; omega) hq))
  have same : eulerCharacteristic k p U = eulerCharacteristic k p V := eqn n (le_max_left _ _)
  have dims : Module.finrank k (globalSectionsOverField k p U) = Module.finrank k (globalSectionsOverField k p V) := by
    rw [finrank_globalSectionsOverField, finrank_globalSectionsOverField]
    exact_mod_cast (left.symm.trans (same.trans right))
  let S : Y.Modules ⥤ ModuleCat.{u} k := SheafOfModules.evaluation Y.ringCatSheaf (op (⊤ : Y.Opens)) ⋙
    ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appLE ⊤ ⊤ (by simp)).hom
  let ψ : U ⟶ V := T.map φ
  letI : Mono ψ := Functor.map_mono T φ
  letI := recognitionSectionsFinite p U
  letI := recognitionSectionsFinite p V
  let l : globalSectionsOverField k p U →ₗ[k] globalSectionsOverField k p V := (S.map ψ).hom
  have inj : Function.Injective l := Stacks.AlgebraicGeometry.Modules.injective_app_of_mono ψ ⊤
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := l) dims).1 inj
  obtain ⟨v, _⟩ := gen (n : ℤ) (by dsimp [n]; omega)
  let generating : V.GeneratingSections := _root_.SheafOfModules.GeneratingSections.equivOfIso
    (Stacks.AmplePullbackPart1.tensorIsoTensorModules Y G E) v
  letI : Epi ψ := epi_of_isGeneratedByGlobalSections_of_surjective ψ ⟨generating⟩
    (surjective_sectionsMap_of_surjective_app_top ψ onto)
  letI : IsIso (T.map φ) := isIso_of_mono_of_epi ψ
  exact isIso_of_reflects_iso φ T

/-- A finite schematically dominant map with matching eventual polarized Euler
characteristics is an isomorphism, including when the target may be nonnormal. -/
theorem finite_isIso_of_eventual_twistEuler_eq {k : Type u} [Field k] {X Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) [IsProper p] (f : X ⟶ Y) [IsFinite f] [IsSchemeTheoreticallyDominant f]
    (L : Y.Modules) [Stacks.Ample.IsInvertibleModule Y L] (ample : Scheme.Modules.IsAmple Y L)
    (bound : ℕ) (eqn : ∀ n : ℕ, bound ≤ n →
      let E := tensorPowModule Y L (n : ℤ)
      letI : E.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k p E
      letI : Stacks.Ample.IsInvertibleModule X ((Scheme.Modules.pullback f).obj E) := isInvertible_pullbackObj f E
      letI : ((Scheme.Modules.pullback f).obj E).IsCoherent :=
        AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k (f ≫ p) _
      eulerCharacteristic k p E = eulerCharacteristic k (f ≫ p) ((Scheme.Modules.pullback f).obj E)) : IsIso f := by
  classical
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian p
  let O := _root_.SheafOfModules.unit Y.ringCatSheaf
  let OX := _root_.SheafOfModules.unit X.ringCatSheaf
  let M := (Scheme.Modules.pushforward f).obj OX
  letI : O.IsCoherent := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k p
  letI : OX.IsCoherent := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k (f ≫ p)
  letI : M.IsCoherent := Stacks.AlgebraicGeometry.FiniteDirectImageCoherent.isCoherent_pushforward_of_isFinite f OX
  let φ : O ⟶ M := _root_.SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
  letI : Mono φ := f.mono_unitToPushforwardObjUnit
  haveI : IsIso φ := by
    apply isIso_of_mono_of_eventual_twistEuler_eq p L ample φ bound
    intro n hn
    let E := tensorPowModule Y L (n : ℤ)
    let V := (Scheme.Modules.pullback f).obj E
    letI : Stacks.Ample.IsInvertibleModule X V := isInvertible_pullbackObj f E
    letI : E.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k p E
    letI : V.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k (f ≫ p) V
    letI : V.IsQuasicoherent := isQuasicoherent_of_isCoherent V
    letI : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf E :=
      (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 (by infer_instance)
    letI : ((Scheme.Modules.pushforward f).obj V).IsCoherent :=
      Stacks.AlgebraicGeometry.FiniteDirectImageCoherent.isCoherent_pushforward_of_isFinite f V
    letI : (M ⊗ E : Y.Modules).IsCoherent := AlgebraicGeometry.SheafOfModules.tensorSheaf_isCoherent Y.toRingedSpace M E
    letI : (O ⊗ E : Y.Modules).IsCoherent := AlgebraicGeometry.SheafOfModules.tensorSheaf_isCoherent Y.toRingedSpace O E
    let e : (Scheme.Modules.pushforward f).obj V ≅ M ⊗ E :=
      (Scheme.Modules.pushforward f).mapIso (λ_ V).symm ≪≫
        (Stacks.ProjectionFormula.pushforwardTensorRightNatIso f E).app OX
    exact (eulerCharacteristic_unit_tensorSheaf k p E inferInstance inferInstance).trans
      ((eqn n hn).trans ((eulerCharacteristic_pushforward_of_isAffineHom k f p V
        inferInstance inferInstance).symm.trans (eulerCharacteristic_eq_of_iso k p e)))
  refine (IsZariskiLocalAtTarget.iff_of_openCover (P := .isomorphisms _) Y.affineCover).mpr fun i => ?_
  let U : Y.affineOpens := ⟨_, isAffineOpen_opensRange (Y.affineCover.f i)⟩
  have bij : Function.Bijective (f.app U.1) := ConcreteCategory.bijective_of_isIso
    ((SheafOfModules.evaluation Y.ringCatSheaf (op U.1)).map φ)
  letI : IsIso (f.app U.1) := (ConcreteCategory.isIso_iff_bijective _).2 bij
  exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
    (morphismRestrictOpensRange f (Y.affineCover.f i))).mp
    ((isIso_morphismRestrict_iff_isIso_app f U.2).2 inferInstance)

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
namespace FanoThreefolds.PanelE

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

/-- Three backward differences of the fourth binomial coefficient leave a linear term. -/
private theorem chooseFourThirdDifference (d : ℕ) :
    ((d+4).choose 4 : ℤ) - 3 * ((d+3).choose 4 : ℤ) +
      3 * ((d+2).choose 4 : ℤ) - ((d+1).choose 4 : ℤ) = d+1 := by
  have pascal (n r : ℕ) : ((n+1).choose (r+1) : ℤ) =
      (n.choose r : ℤ) + (n.choose (r+1) : ℤ) := by
    exact_mod_cast Nat.choose_succ_succ n r
  have a : ((d+4).choose 4 : ℤ) = ((d+3).choose 3 : ℤ) + ((d+3).choose 4 : ℤ) := pascal (d+3) 3
  have b : ((d+3).choose 4 : ℤ) = ((d+2).choose 3 : ℤ) + ((d+2).choose 4 : ℤ) := pascal (d+2) 3
  have c : ((d+2).choose 4 : ℤ) = ((d+1).choose 3 : ℤ) + ((d+1).choose 4 : ℤ) := pascal (d+1) 3
  have e : ((d+3).choose 3 : ℤ) = ((d+2).choose 2 : ℤ) + ((d+2).choose 3 : ℤ) := pascal (d+2) 2
  have f : ((d+2).choose 3 : ℤ) = ((d+1).choose 2 : ℤ) + ((d+1).choose 3 : ℤ) := pascal (d+1) 2
  have h : ((d+2).choose 2 : ℤ) = (d : ℤ)+1 + ((d+1).choose 2 : ℤ) := by
    simpa only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one] using pascal (d+1) 1
  linarith only [a,b,c,e,f,h]

/-- On the actual equation subscheme of an arbitrary nonzero form in projective
four-space, the integral cube of the hyperplane equals its polynomial degree. -/
theorem equation_hyperplaneCube {k : Type u} [Field k] {d : ℕ} (F : polyGrading k 4 d)
    (nz : F.val ≠ 0) (dim : topologicalKrullDim (fourSpaceEquationIdeal F).subscheme = 3)
    [Stacks.Ample.IsInvertibleModule _ (restrictedTwist (fourSpaceEquationIdeal F).subschemeι 1)] :
    let i := (fourSpaceEquationIdeal F).subschemeι
    selfIntersectionNumber k (i ≫ projToSpecCoeff k 4) (𝟙 _) 3 dim.le (restrictedTwist i 1) = d := by
  let D := fourSpaceEquationIdeal F
  let i := D.subschemeι
  let s := i ≫ projToSpecCoeff k 4
  let H := restrictedTwist i 1
  obtain ⟨p, deg, vals, lead⟩ := tensorEulerPolynomialWithDegree s 3 dim H
  have nd := Polynomial.natDegree_le_iff_degree_le.mpr deg
  have expandP (x : ℚ) :
      p.eval x = p.coeff 0 + p.coeff 1*x + p.coeff 2*x^2 + p.coeff 3*x^3 := by
    rw [Polynomial.eval_eq_sum_range' (n := 4) (by omega : p.natDegree < 4) x]
    simp [Finset.sum_range_succ]
  have val (n : ℤ) : p.eval (n : ℚ) = (embeddedTwistEuler i n : ℚ) := by
    let N := Stacks.SheafOfModules.Invertible.tensorPower D.subscheme.presheaf D.subscheme.ringCatSheaf.2 H n
    let e : N ≅ restrictedTwist i n := Stacks.PowerFamilyBridge.tensorPowerModuleIso D.subscheme H n ≪≫
      (restrictedTwistIsoPolarizationPower i H (Iso.refl _) n).symm
    exact (vals n).trans (congrArg (fun z : ℤ => (z : ℚ)) (@eulerCharacteristic_eq_of_iso
      k _ D.subscheme s _ N (restrictedTwist i n) (SheafOfModules.isCoherent_of_isInvertible k s N)
        (embeddedTwist_coherent i n) e))
  have euler (m : ℕ) : embeddedTwistEuler i (-((m+2 : ℕ) : ℤ)) =
      ((m+1).choose 4 : ℤ) - ((d+(m+1)).choose 4 : ℤ) := by
    change embeddedTwistEuler (fourSpaceEquationIdeal F).subschemeι _ = _
    rw [equationTwistEuler_sub F nz, show -((m+2 : ℕ) : ℤ) - (d : ℤ) = -(((d+m)+2 : ℕ) : ℤ) by omega,
      fourSpace_inverseTwist_euler k m, fourSpace_inverseTwist_euler k (d+m), Nat.add_assoc]
  have sample (m : ℕ) := (expandP ((-((m+2 : ℕ) : ℤ)) : ℚ)).symm.trans
    ((val (-((m+2 : ℕ) : ℤ))).trans (congrArg (fun z : ℤ => (z : ℚ)) (euler m)))
  have a := sample 0
  have b := sample 1
  have c := sample 2
  have e := sample 3
  norm_num [show Nat.choose 1 4 = 0 by decide, show Nat.choose 2 4 = 0 by decide,
    show Nat.choose 3 4 = 0 by decide, show Nat.choose 4 4 = 1 by decide] at a b c e
  have bin : ((d+4).choose 4 : ℚ) - 3*((d+3).choose 4 : ℚ) +
      3*((d+2).choose 4 : ℚ) - ((d+1).choose 4 : ℚ) = (d : ℚ)+1 := by
    exact_mod_cast chooseFourThirdDifference d
  have cube : (selfIntersectionNumber k s (𝟙 D.subscheme) 3 dim.le H : ℚ) = d := by
    norm_num [Nat.factorial] at lead
    linarith only [lead, a, b, c, e, bin]
  exact_mod_cast cube

/-- For an actual integral threefold embedded in polynomial four-space, the
numerical cube fixes the degree of a single equation defining its scheme image. -/
theorem exists_equation_of_embedded_cube {k : Type u} [Field k] {Y : Scheme.{u}} [IsIntegral Y]
    (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 4)) [IsClosedImmersion i]
    (dy : topologicalKrullDim Y = 3) (d : ℕ) [Stacks.Ample.IsInvertibleModule Y (restrictedTwist i 1)]
    (cube : selfIntersectionNumber k (i ≫ projToSpecCoeff k 4) (𝟙 _) 3 dy.le (restrictedTwist i 1) = d) :
    ∃ F : polyGrading k 4 d, F.val ≠ 0 ∧ i.ker = fourSpaceEquationIdeal F := by
  obtain ⟨m, G, nz, ker⟩ := exists_equation_of_embedded_threefold i dy
  obtain ⟨e, tri⟩ := presentation_of_kernel i (fourSpaceEquationIdeal G) ker
  let j := (fourSpaceEquationIdeal G).subschemeι
  have dim := (IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph).symm.trans dy
  letI : Stacks.Ample.IsInvertibleModule _ (restrictedTwist j 1) := doubleQuadricTwistInvertible j 1
  have eqm := (hyperplaneCubeOverIso e j i tri dy dim).trans (equation_hyperplaneCube G nz dim)
  have eq : m = d := by exact_mod_cast eqm.symm.trans cube
  subst m
  exact ⟨G, nz, ker⟩

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory
open Stacks.Ample (tensorPowModule)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

universe u

namespace FanoThreefolds.PanelE

attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

private theorem exists_linePowerEulerPolynomial {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (dim : topologicalKrullDim X = 3)
    (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H] :
    ∃ p : Polynomial ℚ, p.natDegree ≤ 3 ∧ ∀ n : ℤ, p.eval (n : ℚ) = (linePowerEuler s H n : ℚ) := by
  obtain ⟨p, degree, vals, _⟩ := tensorEulerPolynomialWithDegree s 3 dim H
  refine ⟨p, Polynomial.natDegree_le_iff_degree_le.mpr degree, fun n => ?_⟩
  let N := Stacks.SheafOfModules.Invertible.tensorPower X.presheaf X.ringCatSheaf.2 H n
  exact (vals n).trans (congrArg (fun z : ℤ => (z : ℚ)) (@eulerCharacteristic_eq_of_iso
    k _ X s _ N (tensorPowModule X H n) (SheafOfModules.isCoherent_of_isInvertible k s N)
    (SheafOfModules.isCoherent_of_isInvertible k s _) (Stacks.PowerFamilyBridge.tensorPowerModuleIso X H n)))

/-- The dimension of the first anticanonical section space determines all integral
twist Euler characteristics on smooth Fano threefolds over the original field. -/
theorem anticanonicalEuler_eq_of_sectionRank_eq {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X Y : Scheme.{u}} (s : X ⟶ Spec (.of k)) (t : Y ⟶ Spec (.of k))
    [IsProjectiveVariety k s] [Smooth s] [IsProjectiveVariety k t] [Smooth t]
    (dx : topologicalKrullDim X = 3) (dy : topologicalKrullDim Y = 3)
    (H : X.Modules) (L : Y.Modules) [Stacks.Ample.IsInvertibleModule X H] [Stacks.Ample.IsInvertibleModule Y L]
    (hx : H ≅ sheafDual (canonicalBundle s)) (hy : L ≅ sheafDual (canonicalBundle t))
    (ax : Scheme.Modules.IsAmple X H) (ay : Scheme.Modules.IsAmple Y L)
    (rank : Module.finrank k (globalSectionsOverField k s H) = Module.finrank k (globalSectionsOverField k t L))
    (n : ℤ) : linePowerEuler s H n = linePowerEuler t L n := by
  obtain ⟨p, dp, ep⟩ := exists_linePowerEulerPolynomial s dx H
  obtain ⟨q, dq, eq⟩ := exists_linePowerEulerPolynomial t dy L
  obtain ⟨a, b, c, d⟩ := anticanonicalPolarizedEulerFour s dx H hx ax
  obtain ⟨e, f, g, h⟩ := anticanonicalPolarizedEulerFour t dy L hy ay
  have agree (m : ℤ) (hm : m = 0 ∨ m = 1 ∨ m = -1 ∨ m = -2) :
      p.eval (m : ℚ) = q.eval (m : ℚ) := by
    rw [ep, eq]
    rcases hm with rfl | rfl | rfl | rfl <;> simp only [a,b,c,d,e,f,g,h,rank]
  let values : Finset ℚ := {-2,-1,0,1}
  have pq : p = q := by
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq' p q values
    · intro v hv
      simp only [values, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · simpa using agree (-2) (by decide)
      · simpa using agree (-1) (by decide)
      · simpa using agree 0 (by decide)
      · simpa using agree 1 (by decide)
    · have size : values.card = 4 := by decide
      rw [size]
      omega
  have values_eq := (ep n).symm.trans ((congrArg (fun r : Polynomial ℚ => r.eval (n : ℚ)) pq).trans (eq n))
  exact_mod_cast values_eq

/-- Even a singular integral quartic image has the same Hilbert polynomial as a
smooth anticanonically polarized threefold with five independent sections. The
hypersurface sequence compares it with the actual smooth Fermat model. -/
theorem quarticImageEuler_eq {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X Y : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (anti : H ≅ sheafDual (canonicalBundle s)) (ample : Scheme.Modules.IsAmple X H)
    (five : Module.finrank k (globalSectionsOverField k s H) = 5)
    (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 4)) [IsClosedImmersion i]
    (F : polyGrading k 4 4) (nz : F.val ≠ 0) (ker : i.ker = fourSpaceEquationIdeal F) (n : ℤ) :
    embeddedTwistEuler i n = linePowerEuler s H n := by
  let E := fermatQuarticEquation k
  let a := (quarticAuxiliaryIdeal E).subschemeι
  let t := a ≫ projToSpecCoeff k 4
  let L := restrictedTwist a 1
  obtain ⟨enz, smooth⟩ := fermatQuarticEquation_smooth k
  obtain ⟨proj, sm, _, dimZ, _, inv, _, _, _, ⟨iso⟩, aL, _, cube, _⟩ :=
    smoothQuarticThreefoldStatement_proved k _ a E enz (quarticAuxiliaryIdeal E).ker_subschemeι smooth
  letI : IsProjectiveVariety k t := proj
  letI : Smooth t := sm
  letI : Stacks.Ample.IsInvertibleModule _ L := inv
  have vol := anticanonicalVolume_eq_twice_sections_sub_six t dimZ L iso.symm aL
  change selfIntersectionNumber k t (𝟙 _) 3 dimZ.le L = 4 at cube
  have rank : Module.finrank k (globalSectionsOverField k t L) = 5 := by omega
  obtain ⟨e, tri⟩ := presentation_of_kernel i (fourSpaceEquationIdeal F) ker
  calc
    embeddedTwistEuler i n = embeddedTwistEuler (fourSpaceEquationIdeal F).subschemeι n :=
      embeddedTwistEuler_eq_of_overIso e _ i tri n
    _ = embeddedTwistEuler a n := (equationTwistEuler_sub F nz n).trans (equationTwistEuler_sub E enz n).symm
    _ = linePowerEuler t L n := @eulerCharacteristic_eq_of_iso k _ _ t _ (restrictedTwist a n)
      (tensorPowModule _ L n) (embeddedTwist_coherent a n) (SheafOfModules.isCoherent_of_isInvertible k t _)
      (restrictedTwistIsoPolarizationPower a L (Iso.refl _) n)
    _ = linePowerEuler s H n := anticanonicalEuler_eq_of_sectionRank_eq t s dimZ dim L H
      iso.symm anti aL ample (rank.trans five.symm) n

/-- In the five-section case a supplied finite degree-one image map is an actual
isomorphism over its image, and its composite with the inclusion is a closed immersion.
The integral image is recovered as a quartic before its smoothness is known. -/
theorem genusThree_degreeOne_isClosedImmersion {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 4)) [IsClosedImmersion i]
    (f : X ⟶ Y) [IsFinite f] [IsDominant f]
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s] (dx : topologicalKrullDim X = 3)
    (tri : f ≫ (i ≫ projToSpecCoeff k 4) = s)
    (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H] (anti : H ≅ sheafDual (canonicalBundle s))
    (ample : Scheme.Modules.IsAmple X H) (pol : (Scheme.Modules.pullback f).obj (restrictedTwist i 1) ≅ H)
    (five : Module.finrank k (globalSectionsOverField k s H) = 5) (one : degreeOver f = 1) :
    IsIso f ∧ IsClosedImmersion (f ≫ i) := by
  subst s
  let q := i ≫ projToSpecCoeff k 4
  let L := restrictedTwist i 1
  letI : IsProper q := inferInstanceAs (IsProper (i ≫ projToSpecCoeff k 4))
  letI : Stacks.Ample.IsInvertibleModule Y L := doubleQuadricTwistInvertible i 1
  letI : Stacks.Ample.IsInvertibleModule X ((Scheme.Modules.pullback f).obj L) := isInvertible_pullbackObj f L
  letI : IsSchemeTheoreticallyDominant f := IsSchemeTheoreticallyDominant.of_isDominant f
  have dy := (topologicalKrullDim_eq_of_isFinite_of_isDominant f).symm.trans dx
  have prod := anticanonicalImage_degree_product (f ≫ q) dx q dy f rfl L H pol anti ample
  have cube : selfIntersectionNumber k q (𝟙 _) 3 dy.le L = 4 := by
    change Module.finrank k (globalSectionsOverField k (f ≫ q) H) = 5 at five
    rw [one, five] at prod
    norm_num at prod
    exact prod
  obtain ⟨F, nz, ker⟩ := exists_equation_of_embedded_cube i dy 4 cube
  have aL : Scheme.Modules.IsAmple Y L := Scheme.Modules.isAmple_modulePullback_of_isClosedImmersion i _
    ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple _ _).2 (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k 4))
  letI : IsIso f := by
    apply finite_isIso_of_eventual_twistEuler_eq q f L aL 0
    intro n _
    let E := tensorPowModule Y L (n : ℤ)
    let V := (Scheme.Modules.pullback f).obj E
    let W := tensorPowModule X H (n : ℤ)
    letI : E.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k q E
    letI : Stacks.Ample.IsInvertibleModule X V := isInvertible_pullbackObj f E
    letI : V.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k (f ≫ q) V
    letI : W.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k (f ≫ q) W
    let e : V ≅ W :=
      Stacks.AlgebraicGeometry.HyperplaneTwistSequence.pullbackTensorPowModuleIntIso f L (n : ℤ) ≪≫
        Stacks.AlgebraicGeometry.HyperplaneTwistSequence.tensorPowModuleIsoOfIsoInt X _ H pol n
    have l := @eulerCharacteristic_eq_of_iso k _ Y q _ (restrictedTwist i n) E (embeddedTwist_coherent i n)
      inferInstance (restrictedTwistIsoPolarizationPower i L (Iso.refl _) n)
    exact l.symm.trans ((quarticImageEuler_eq (f ≫ q) dx H anti ample five i F nz ker n).trans
      (eulerCharacteristic_eq_of_iso k (f ≫ q) e).symm)
  exact ⟨inferInstance, inferInstance⟩

/-- A generated five-section anticanonical system has exactly the two original map
alternatives. In the degree-one case the supplied threefold is embedded as a quartic. -/
theorem genusThreeCompleteMap_of_generation {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dx : topologicalKrullDim X = 3) :
    let A := sheafDual (canonicalBundle s)
    letI ha : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dx
    let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 ha
    Scheme.Modules.IsAmple X A → MMP.Mori.picardNumber s = 1 →
    IsGreatest {n : ℤ | 0 < n ∧ ∃ c : X.picardGroup, X.picardClass A a = n • c} 1 →
    Module.finrank k (globalSectionsOverField k s A) = 5 →
    Stacks.ProjectiveFromSections.GeneratesStalks (id : Γ(A, ⊤) → Γ(A, ⊤)) →
    ∃ j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 4), IsFinite j ∧
      j ≫ projToSpecCoeff k 4 = s ∧ Nonempty (restrictedTwist j 1 ≅ A) ∧
      Function.Bijective (pullbackSectionTop j (twistingSheaf (polyGrading k 4) 1)) ∧
      ((IsClosedImmersion j ∧ ∃ F : polyGrading k 4 4, F.val ≠ 0 ∧ j.ker = fourSpaceEquationIdeal F) ∨
       ∃ (_ : IsIntegral X) (_ : IsIntegral j.ker.subscheme) (p : X ⟶ j.ker.subscheme)
         (_ : IsFinite p) (_ : IsDominant p), p ≫ j.ker.subschemeι = j ∧ Function.Surjective p ∧ degreeOver p = 2) := by
  let A := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dx
  refine fun ample rho index five gen => ?_
  change Module.finrank k (globalSectionsOverField k s A) = 5 at five
  obtain ⟨m, j, count, finite, tri, ⟨pol⟩, complete, intX, intY, p, hf, hd, fac, sur, deg⟩ :=
    anticanonicalImageDegreeOfGenerationStatement_proved k X s dx ample rho index gen
  change Module.finrank k (globalSectionsOverField k s A) = m+1 at count
  have hm : m = 4 := by omega
  subst m
  refine ⟨j, finite, tri, ⟨pol⟩, complete, ?_⟩
  rcases deg with one | two
  · left
    letI : IsIntegral X := intX
    letI : IsIntegral j.ker.subscheme := intY
    letI : IsFinite p := hf
    letI : IsDominant p := hd
    let i := j.ker.subschemeι
    letI : IsClosedImmersion i := IsClosedImmersion.instSubschemeι _
    let T := twistingSheaf (polyGrading k 4) 1
    have htri : p ≫ (i ≫ projToSpecCoeff k 4) = s := by rw [← Category.assoc, fac, tri]
    let hpol : (Scheme.Modules.pullback p).obj (restrictedTwist i 1) ≅ A :=
      (Scheme.Modules.pullbackComp p i).app T ≪≫ (Scheme.Modules.pullbackCongr fac).app T ≪≫ pol
    obtain ⟨_, closed⟩ := genusThree_degreeOne_isClosedImmersion i p s dx htri A (Iso.refl _) ample hpol five one
    letI : IsClosedImmersion j := fac ▸ closed
    letI : Stacks.Ample.IsInvertibleModule X (restrictedTwist j 1) := doubleQuadricTwistInvertible j 1
    letI base : IsProjectiveVariety k (j ≫ projToSpecCoeff k 4) := tri.symm ▸ (inferInstance : IsProjectiveVariety k s)
    letI sm : Smooth (j ≫ projToSpecCoeff k 4) := tri.symm ▸ (inferInstance : Smooth s)
    have v := anticanonicalVolume_eq_twice_sections_sub_six s dx A (Iso.refl _) ample
    have cubeA : selfIntersectionNumber k s (𝟙 _) 3 dx.le A = 4 := by omega
    have cube := (intersectionNumber_eq_of_forall_iso k s (𝟙 X) 3 dx.le
      (fun _ => restrictedTwist j 1) (fun _ => A) (fun _ => ⟨pol⟩)).trans cubeA
    have of_structure (t : X ⟶ Spec (.of k)) [IsProper t] (ht : t = s) :
        selfIntersectionNumber k t (𝟙 X) 3 dx.le (restrictedTwist j 1) = 4 := by
      subst t
      exact cube
    exact ⟨inferInstance, exists_equation_of_embedded_cube j dx 4 (of_structure _ tri)⟩
  · exact Or.inr ⟨intX, intY, p, hf, hd, fac, sur, two⟩

/-- The four-section case of a generated anticanonical system is a finite flat
rank-two map onto the original projective three-space, including at branch points. -/
theorem genusTwoCompleteMap_of_generation {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dx : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (anti : H ≅ sheafDual (canonicalBundle s)) (ample : Scheme.Modules.IsAmple X H)
    (four : Module.finrank k (globalSectionsOverField k s H) = 4)
    (gen : Stacks.ProjectiveFromSections.GeneratesStalks (id : Γ(H, ⊤) → Γ(H, ⊤))) :
    ∃ j : X ⟶ DoubleSolidBase k, HasCompleteDoubleSolidMap s H j := by
  obtain ⟨j,hf,tri,⟨pol⟩,complete⟩ := finiteCompleteMapOfGeneration s H ample 3 four gen
  let P := DoubleSolidBase k
  let q := projToSpecCoeff k 3
  let L := doubleSolidTwist k 1
  letI : IsFinite j := hf
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  letI : IsIntegral P := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 3
  letI : Stacks.Ample.IsInvertibleModule P L := doubleSolidTwistInvertible k 1
  letI : Stacks.Ample.IsInvertibleModule X ((Scheme.Modules.pullback j).obj L) := isInvertible_pullbackObj j L
  have dy : topologicalKrullDim P = 3 := Stacks.ProjectiveSpace.topologicalKrullDim_proj_fin k (r := 4) (by decide)
  have vol := anticanonicalVolume_eq_twice_sections_sub_six s dx H anti ample
  rw [four] at vol
  have cH : selfIntersectionNumber k s (𝟙 X) 3 dx.le H = 2 := by norm_num at vol; exact vol
  have cube : selfIntersectionNumber k s (𝟙 _) 3 dx.le ((Scheme.Modules.pullback j).obj L) = 2 :=
    (intersectionNumber_eq_of_forall_iso k s (𝟙 X) 3 dx.le (fun _ => (Scheme.Modules.pullback j).obj L)
      (fun _ => H) (fun _ => ⟨pol⟩)).trans cH
  letI : IsDominant j := by
    by_contra h
    have zero := selfIntersectionNumber_pullback_eq_zero_of_not_isDominant k s q j tri 3 h (by decide) dx.le dy L
    omega
  have prod := selfIntersectionNumber_pullback_of_isDominant k s q j tri 3 dx dy L
  have one := doubleSolidBase_hyperplaneCube k dy
  change selfIntersectionNumber k q (𝟙 _) 3 dy.le L = 1 at one
  rw [cube,one,mul_one] at prod
  have deg : degreeOver j = 2 := by exact_mod_cast prod.symm
  letI : SmoothOfRelativeDimension 3 q := Stacks.AlgebraicGeometry.ProjPolyChart.smoothOfRelativeDimension_projToSpecCoeff k 3
  letI : Smooth q := SmoothOfRelativeDimension.smooth (n := 3) (f := q)
  letI : Flat j := doubleSolidFlat_of_finiteDominant s q j (isRegularLocalRing_stalk_of_smooth_over_field s)
    (isRegularLocalRing_stalk_of_smooth_over_field q)
  letI : Stacks.Morphisms.IsFiniteLocallyFree j :=
    (Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation j).2
      ⟨inferInstance, inferInstance, inferInstance⟩
  have rank := Stacks.Morphisms.isFiniteLocallyFreeOfRank_degreeOver j
  rw [deg] at rank
  exact ⟨j, tri, ⟨pol⟩, complete, hf, inferInstance, rank⟩

end FanoThreefolds.PanelE

end
