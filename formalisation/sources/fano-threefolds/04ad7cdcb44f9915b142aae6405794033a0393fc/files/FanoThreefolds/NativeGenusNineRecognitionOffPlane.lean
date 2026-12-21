import FanoThreefolds.NativeGenusNineRecognitionNetPoint
import FanoThreefolds.NativeGenusNineRecognitionMixedLeading
import FanoThreefolds.NativeGenusBoundResidualProducts

open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace Opposite
open Stacks.Divisors (divisorSheaf IsEffectiveCartierDivisor)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open Stacks.Ample (nonvanishingLocus)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (degreeSection)
open FanoThreefolds.PanelG.RegularCut (cutTwist equationIdeal)
open FanoThreefolds.PanelB.LinearSection (One)

universe u
namespace FanoThreefolds.PanelE.GenusNineRecognition
open GenusBound GenusBound.Point GenusBound.Products LowGenus Sym

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
attribute [local instance] recognitionDivisorInvertible
attribute [local instance] PanelG.RegularCut.cutBaseInvertible PanelG.RegularCut.cutTwistInvertible
@[instance_reducible] noncomputable local instance offPlaneTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Y : Scheme.{u}} {n : ℕ}

theorem forms_value (q : X ⟶ Spec (.of k)) (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k n))
    (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M] (pol : cutTwist j 1 ≅ M)
    (F : globalSectionsOverField k q M ≃ₗ[k] One k n)
    (ev : ∀ w, pol.hom.app ⊤ (restrictForms j 1 (F w)) = w)
    (w : globalSectionsOverField k q M) (x : X) :
    x ∈ nonvanishingLocus M w ↔ (F w).val ∉ (j x).asHomogeneousIdeal := by
  have eq := Stacks.Ample.nonvanishingLocus_congr pol (restrictForms j 1 (F w))
  rw [ev] at eq
  rw [eq]
  exact nonvanishing_restrictForms_iff j 1 (F w) x

theorem pull_value (f : X ⟶ Y) (M : Y.Modules) [Stacks.Ample.IsInvertibleModule Y M]
    (w : Γ(M,⊤)) (x : X) :
    x ∈ nonvanishingLocus ((Scheme.Modules.pullback f).obj M)
        (pullbackSectionTop f M w) ↔ f x ∈ nonvanishingLocus M w := by
  have eq := Stacks.NonvanishingPullback.preimage_nonvanishingLocus_pullbackGlobalSections f M w
  rw [pullbackGlobalSections_eq_pullbackSectionTop f M w] at eq
  exact Set.ext_iff.mp eq.symm x

theorem fixed_value [IsIntegral X] (M N : X.Modules)
    [Stacks.Ample.IsInvertibleModule X M] [Stacks.Ample.IsInvertibleModule X N]
    (E : X.IdealSheafData) [IsEffectiveCartierDivisor E] (e : M ⊗ divisorSheaf E ≅ N)
    (w : Γ(M,⊤)) (x : X) (off : x ∉ E.support) :
    x ∈ nonvanishingLocus N ((fixedResidualMultiply M E ≫ e.hom).app ⊤ w) ↔
      x ∈ nonvanishingLocus M w := by
  have eq : zeroScheme X N ((fixedResidualMultiply M E ≫ e.hom).app ⊤ w) =
      E * zeroScheme X M w := by
    by_cases z : w = 0
    · rw [z,map_zero,zeroScheme_zero,zeroScheme_zero,← Scheme.IdealSheafData.zero_eq_bot,mul_zero]
    exact fixedResidual_zeroScheme_mul M N E e w z
  rw [mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme,
    mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme,eq]
  change (¬ (x ∈ E.support ∨ x ∈ (zeroScheme X M w).support)) ↔ _
  exact ⟨fun h a => h (Or.inr a),fun h => not_or.mpr ⟨off,h⟩⟩

private theorem plane_value (q : X ⟶ Spec (.of k)) (ι : Leading.Plane k ⟶ X)
    (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M]
    (e : (Scheme.Modules.pullback ι).obj M ≅ Leading.twist k 2)
    (r : globalSectionsOverField k q M →ₗ[k] PlaneForms k 2)
    (read : Leading.Reads q ι M 2 e r)
    (w : globalSectionsOverField k q M) (x : Leading.Plane k) :
    ι x ∈ nonvanishingLocus M w ↔ (r w).val ∉ x.asHomogeneousIdeal := by
  let L := (Scheme.Modules.pullback ι).obj M
  letI : Stacks.Ample.IsInvertibleModule _ L := isInvertible_pullbackObj ι M
  letI : Stacks.Ample.IsInvertibleModule _ (Leading.twist k 2) := PanelG.RegularCut.cutBaseInvertible k 2 2
  have eq := Stacks.Ample.nonvanishingLocus_congr e (pullbackSectionTop ι M w)
  rw [← read w] at eq
  rw [← pull_value ι M w x,← eq]
  have deg := Stacks.AlgebraicGeometry.ProjDegreeOneRepresents.nonvanishingLocus_degreeSection_eq_basicOpen
    (polyGrading k 2) (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 3) k)
    (d:=1) Nat.one_pos 2 (r w)
  exact Set.ext_iff.mp deg x

theorem off_plane (q : X ⟶ Spec (.of k)) (ι : Leading.Plane k ⟶ X)
    (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M]
    (e : (Scheme.Modules.pullback ι).obj M ≅ Leading.twist k 2)
    (r : globalSectionsOverField k q M →ₗ[k] PlaneForms k 2)
    (read : Leading.Reads q ι M 2 e r)
    (U : Seven k →ₗ[k] globalSectionsOverField k q M)
    (f : Frame (r.comp U))
    (π : Seven k →ₗ[k] k) (nz : cubic (π ∘ f.y) ≠ 0)
    (x : X) (hx : ∀ L, x ∈ nonvanishingLocus M (U L) ↔ π L ≠ 0) :
    x ∉ Set.range ι := by
  rintro ⟨a,rfl⟩
  let I := a.asHomogeneousIdeal.toIdeal
  let ψ := Ideal.Quotient.mkₐ k I
  let R := ψ.toLinearMap.comp ((PlaneForms k 2).subtype.comp (r.comp U))
  have eq (L) : R L = 0 ↔ π L = 0 := by
    change Ideal.Quotient.mk I (r (U L)).val = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact not_iff_not.mp ((plane_value q ι M e r read (U L) a).symm.trans (hx L))
  have sqv : R ∘ f.y = Sym.sq (fun i : Fin 3 => ψ (MvPolynomial.X i)) := by
    refine Eq.trans ?_ (sq_map ψ.toRingHom MvPolynomial.X)
    exact funext fun i => congrArg ψ (f.read_y i)
  apply f.cubic_compare π R nz eq
  rw [sqv,cubic_sq]

set_option maxHeartbeats 750000 in
theorem subsystem_point [IsIntegral X] (s : Y ⟶ Spec (.of k)) (g : X ⟶ Y)
    (H : Y.Modules) [Stacks.Ample.IsInvertibleModule Y H]
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6)) [IsProper j]
    (M N : X.Modules) [Stacks.Ample.IsInvertibleModule X M] [Stacks.Ample.IsInvertibleModule X N]
    (pol : cutTwist j 1 ≅ M)
    (E : X.IdealSheafData) [IsEffectiveCartierDivisor E]
    (e : M ⊗ divisorSheaf E ≅ N) (n : N ⊗ divisorSheaf E ≅ (Scheme.Modules.pullback g).obj H)
    (I : globalSectionsOverField k (g ≫ s) M →ₗ[k] globalSectionsOverField k (g ≫ s) N)
    (J : globalSectionsOverField k (g ≫ s) N →ₗ[k] globalSectionsOverField k s H)
    (app : ∀ x, I x = (fixedResidualMultiply M E ≫ e.hom).app ⊤ x)
    (appJ : ∀ x, pullbackSectionTop g H (J x) = (fixedResidualMultiply N E ≫ n.hom).app ⊤ x)
    (F : globalSectionsOverField k (g ≫ s) M ≃ₗ[k] Seven k)
    (ev : ∀ w, pol.hom.app ⊤ (restrictForms j 1 (F w)) = w)
    (ι : Leading.Plane k ⟶ X) [IsClosedImmersion ι] (image : ι.ker = E)
    (em : (Scheme.Modules.pullback ι).obj M ≅ Leading.twist k 2)
    (r : globalSectionsOverField k (g ≫ s) M →ₗ[k] PlaneForms k 2)
    (read : Leading.Reads (g ≫ s) ι M 2 em r)
    (f : Frame (r.comp F.symm.toLinearMap))
    (π : Seven k →ₗ[k] k) (nz : cubic (π ∘ f.y) ≠ 0)
    (Q : Vec (Quad k)) (ker : (⨆ i, equationIdeal (Q i)) = j.ker)
    (van : ∀ t, onForms π (Q t).val = 0) :
    ∃ y : Y, ∀ L, y ∈ nonvanishingLocus H (J (I (F.symm L))) ↔ π L ≠ 0 := by
  obtain ⟨x,hx⟩ := f.lift_point j Q ker π nz van
  have val (L : Seven k) : x ∈ nonvanishingLocus M (F.symm L) ↔ π L ≠ 0 := by
    rw [forms_value (g ≫ s) j M pol F ev,F.apply_symm_apply,hx]
  have off : x ∉ E.support := by
    have out := off_plane (g ≫ s) ι M em r read F.symm.toLinearMap f π nz x val
    change x ∉ (E.support : Set X)
    rw [← image,ι.support_ker,ι.isClosedMap.isClosed_range.closure_eq]
    exact out
  let G := (Scheme.Modules.pullback g).obj H
  letI : Stacks.Ample.IsInvertibleModule X G := isInvertible_pullbackObj g H
  refine ⟨g x,fun L => ?_⟩
  rw [← pull_value g H _ x,appJ]
  exact (fixed_value N G E n _ x off).trans
    ((show x ∈ nonvanishingLocus N (I (F.symm L)) ↔ x ∈ nonvanishingLocus M (F.symm L) by
      rw [app]
      exact fixed_value M N E e _ x off).trans (val L))

end FanoThreefolds.PanelE.GenusNineRecognition
