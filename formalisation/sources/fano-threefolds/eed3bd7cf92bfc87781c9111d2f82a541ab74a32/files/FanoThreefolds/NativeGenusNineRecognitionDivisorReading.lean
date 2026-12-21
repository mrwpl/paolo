import FanoThreefolds.NativeGenusNineRecognitionOffPlane
import FanoThreefolds.NativeGenusNineRecognitionSystemValues

open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.Ample (nonvanishingLocus)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open FanoThreefolds.PanelG.RegularCut (cutTwist equationIdeal)
open FanoThreefolds.PanelB.LinearSection (One)

universe u v w
namespace FanoThreefolds.PanelE.GenusNineRecognition
open GenusBound GenusBound.Point GenusBound.Products LowGenus Sym

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
attribute [local instance] recognitionDivisorInvertible
attribute [local instance] PanelG.RegularCut.cutBaseInvertible PanelG.RegularCut.cutTwistInvertible
@[instance_reducible] noncomputable local instance memberReadingTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Y : Scheme.{u}} {m : ℕ}
open GenusBound.Projection MvPolynomial

theorem homogeneous_cubic {ι : Type*} (Y : Six (MvPolynomial ι k))
    (hY : ∀ i, IsHomogeneous (Y i) 1) : IsHomogeneous (cubic Y) 3 := by
  have eq : cubic Y = Y 0 * cof Y 0 + Y 1 * cof Y 1 + Y 2 * cof Y 2 := by
    simp [cubic,cof]
    ring
  rw [eq]
  have each (i : Fin 6) : IsHomogeneous (Y i * cof Y i) 3 :=
    (hY i).mul (homogeneous_cof Y hY i)
  exact ((each 0).add (each 1)).add (each 2)

private theorem member_iso (i : X ⟶ Y) (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k m))
    (H : Y.Modules) (pol : cutTwist j 1 ≅ H) :
    ∃ e : cutTwist (i ≫ j) 1 ≅ (Scheme.Modules.pullback i).obj H, ∀ L : One k m,
      e.hom.app ⊤ (restrictForms (i ≫ j) 1 L) =
        pullbackSectionTop i H (pol.hom.app ⊤ (restrictForms j 1 L)) := by
  let T := twistingSheaf (polyGrading k m) 1
  let a := (Scheme.Modules.pullbackComp i j).app T
  let b := (Scheme.Modules.pullback i).mapIso pol
  refine ⟨a.symm ≪≫ b,fun L => ?_⟩
  let s := degreeSection (polyGrading k m) 1 L
  exact (congrArg (b.hom.app ⊤) (pullbackSectionTop_comp i j T s)).trans
    (pullbackSectionTop_naturality i pol.hom (restrictForms j 1 L))

private theorem member_determinant [IsIntegral X] (s : Y ⟶ Spec (.of k)) (i : X ⟶ Y)
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k m))
    (H : Y.Modules) [Stacks.Ample.IsInvertibleModule Y H] (pol : cutTwist j 1 ≅ H)
    (F : globalSectionsOverField k s H ≃ₗ[k] One k m)
    (ev : ∀ w, pol.hom.app ⊤ (restrictForms j 1 (F w)) = w)
    {R : Type u} [CommRing R] [Algebra k R] (φ : MvPolynomial (Fin (m+1)) k →ₐ[k] R)
    (ker : ∀ d (G : polyGrading k m d), φ G.val = 0 ↔
      G.val ∈ ((i ≫ j) (genericPoint X)).asHomogeneousIdeal)
    {r : Seven k →ₗ[k] PlaneForms k 2} (f : Frame r)
    (U : Seven k →ₗ[k] globalSectionsOverField k s H)
    (π : Seven k →ₗ[k] k) (nz : cubic (π ∘ f.y) ≠ 0)
    (x : X) (live : ∀ L, i x ∈ nonvanishingLocus H (U L) ↔ π L ≠ 0) :
    cubic (fun t => φ (F (U (f.y t))).val) ≠ 0 := by
  let I := (j (i x)).asHomogeneousIdeal.toIdeal
  let ψ := Ideal.Quotient.mkₐ k I
  let M := ψ.toLinearMap.comp ((One k m).subtype.comp (F.toLinearMap.comp U))
  have test (L) : M L = 0 ↔ π L = 0 := by
    change Ideal.Quotient.mk I (F (U L)).val = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact not_iff_not.mp ((forms_value s j H pol F ev (U L) (i x)).symm.trans (live L))
  have ne := f.cubic_compare π M nz test
  let y : Six (MvPolynomial (Fin (m+1)) k) := fun t => (F (U (f.y t))).val
  let G : polyGrading k m 3 := ⟨cubic y,homogeneous_cubic y (fun t => (F (U (f.y t))).property)⟩
  intro h
  have zero : φ G.val = 0 := (cubic_map φ.toRingHom y).symm.trans h
  have mem := (ker 3 G).mp zero
  have van := equation_of_generic (i ≫ j) 3 G mem
  have kill : cubic y ∈ I := mem_imagePrime_of_equation (i ≫ j) 3 G van x
  exact ne ((cubic_map ψ.toRingHom y).trans (Ideal.Quotient.eq_zero_iff_mem.mpr kill))

set_option maxHeartbeats 620000 in
theorem values_on_member [IsIntegral X] [IsLocallyNoetherian X]
    (s : Y ⟶ Spec (.of k)) (i : X ⟶ Y) [IsClosedImmersion i]
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k m)) [IsClosedImmersion j]
    (ci : CompletePolarization s j)
    (H : Y.Modules) [Stacks.Ample.IsInvertibleModule Y H] (pol : cutTwist j 1 ≅ H)
    {r : Seven k →ₗ[k] PlaneForms k 2} (f : Frame r)
    (U : Seven k →ₗ[k] globalSectionsOverField k s H)
    (π : Seven k →ₗ[k] k) (nz : cubic (π ∘ f.y) ≠ 0)
    (x : X) (live : ∀ L, i x ∈ nonvanishingLocus H (U L) ↔ π L ≠ 0) :
    let L := (Scheme.Modules.pullback i).obj H
    ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra k R)
      (A : globalSectionsOverField k (i ≫ s) L →ₗ[k] R)
      (B : globalSectionsOverField k (i ≫ s) (L ⊗ L) →ₗ[k] R),
      Function.Injective A ∧ Function.Injective B ∧
      (∀ u v, B (productMap (i ≫ s) L u v) = A u * A v) ∧
      cubic (fun t => A (recognitionRestriction s H i (U (f.y t)))) ≠ 0 := by
  intro L
  letI : Stacks.Ample.IsInvertibleModule X L := isInvertible_pullbackObj i H
  obtain ⟨F,ev⟩ := forms_equiv s j ci H pol
  obtain ⟨e,he⟩ := member_iso i j H pol
  have tri : (i ≫ j) ≫ projToSpecCoeff k m = i ≫ s := (Category.assoc _ _ _).trans
    (congrArg (i ≫ ·) ci.1)
  have inj : Function.Injective (e.hom.app ⊤) := fun _ _ h =>
    Scheme.Modules.hom_app_injective e (op ⊤) h
  obtain ⟨R,cr,dom,alg,φ,A,B,ia,ib,ab,vals,ker⟩ :=
    system_values (i ≫ s) (i ≫ j) tri L e.hom inj
  refine ⟨R,cr,dom,alg,A,B,ia,ib,ab,?_⟩
  have read (w) : A (recognitionRestriction s H i w) = φ (F w).val := by
    have h := he (F w)
    rw [ev] at h
    exact (congrArg A h.symm).trans (vals _)
  have coord : (fun t => A (recognitionRestriction s H i (U (f.y t)))) =
      (fun t => φ (F (U (f.y t))).val) := funext fun _ => read _
  rw [coord]
  exact member_determinant s i j H pol F ev φ ker f U π nz x live

end FanoThreefolds.PanelE.GenusNineRecognition
