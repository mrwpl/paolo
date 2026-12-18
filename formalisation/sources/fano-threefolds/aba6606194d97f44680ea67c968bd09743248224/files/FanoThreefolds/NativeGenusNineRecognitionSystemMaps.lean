import FanoThreefolds.NativeGenusNineRecognitionSystemValues
import FanoThreefolds.NativeGenusNineRecognitionLinearSystem

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.Picard (schemePullbackClassHom)
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf picardClass)
open ProjectiveSpectrum.Proj (twistingSheaf twistTensorIsoTwist degreeSection)
open FanoThreefolds.PanelB (polarizationProduct)

universe u
namespace FanoThreefolds.PanelE.GenusNineRecognition
open GenusBound GenusBound.Point GenusBound.Products GenusBound.Flag

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
attribute [local instance] recognitionDivisorInvertible PanelG.RegularCut.cutBaseInvertible
@[instance_reducible] noncomputable local instance systemMapsTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Y Z : Scheme.{u}}

open PanelG.RegularCut (cutTwist)
open LowGenus TopologicalSpace

namespace ProjectionData

private theorem residual_mono (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M]
    (D : X.IdealSheafData) [eff : IsEffectiveCartierDivisor D] :
    Mono (fixedResidualMultiply M D) := by
  let K := divisorSheaf D
  let b := Stacks.Divisors.canonicalSection' D
  let Q := zeroScheme X K (b.eval (op ⊤))
  have cut : Q = D := Stacks.Divisors.zeroScheme_canonicalSection D
  have reg := (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X K b).mp
    (show IsEffectiveCartierDivisor Q from cut.symm ▸ eff)
  obtain ⟨w,hw⟩ := shortExact_zeroScheme_twist_of_isRegularSection X K b reg M
  exact hw.mono_f

set_option maxHeartbeats 1050000 in
set_option maxRecDepth 4096 in
theorem system_maps [IsIntegral X] [IsLocallyNoetherian X]
    (s : Y ⟶ Spec (.of k)) (f : X ⟶ Y) [IsIso f.c]
    (H : Y.Modules) [Stacks.Ample.IsInvertibleModule Y H]
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6)) [IsProper j]
    (ci : CompletePolarization (f ≫ s) j)
    (E : X.IdealSheafData) [IsEffectiveCartierDivisor E]
    (M N : X.Modules) [Stacks.Ample.IsInvertibleModule X M] [Stacks.Ample.IsInvertibleModule X N]
    (e : M ⊗ divisorSheaf E ≅ N)
    (n : N ⊗ divisorSheaf E ≅ (Scheme.Modules.pullback f).obj H)
    (pol : cutTwist j 1 ≅ M)
    (I : globalSectionsOverField k (f ≫ s) M →ₗ[k] globalSectionsOverField k (f ≫ s) N)
    (app : ∀ x, I x = (fixedResidualMultiply M E ≫ e.hom).app ⊤ x) :
    let q := f ≫ s
    ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra k R)
      (φ : MvPolynomial (Fin 7) k →ₐ[k] R)
      (A : globalSectionsOverField k s H →ₗ[k] R)
      (B : globalSectionsOverField k s (H ⊗ H) →ₗ[k] R)
      (J : globalSectionsOverField k q N →ₗ[k] globalSectionsOverField k s H)
      (K : globalSectionsOverField k q (N ⊗ N) →ₗ[k] globalSectionsOverField k s (H ⊗ H))
      (T : globalSectionsOverField k q (M ⊗ M) →ₗ[k] R)
      (F : globalSectionsOverField k q M ≃ₗ[k] polyGrading k 6 1),
      Function.Injective A ∧ Function.Injective B ∧
      Function.Injective J ∧ Function.Injective K ∧ Function.Injective T ∧
      (∀ x y, B (productMap s H x y) = A x * A y) ∧
      (∀ x y, K (productMap q N x y) = productMap s H (J x) (J y)) ∧
      (∀ x y, T (productMap q M x y) = A (J (I x)) * A (J (I y))) ∧
      (∀ x, A (J (I x)) = φ (F x).val) ∧
      (∀ x, pullbackSectionTop f H (J x) = (fixedResidualMultiply N E ≫ n.hom).app ⊤ x) ∧
      (∀ x, pol.hom.app ⊤ (restrictForms j 1 (F x)) = x) ∧
      ∀ d (G : polyGrading k 6 d), φ G.val = 0 ↔
        G.val ∈ (j (genericPoint X)).asHomogeneousIdeal := by
  intro q
  let L := (Scheme.Modules.pullback f).obj H
  letI : Stacks.Ample.IsInvertibleModule X L := isInvertible_pullbackObj f H
  letI : Mono (fixedResidualMultiply M E) := residual_mono M E
  letI : Mono (fixedResidualMultiply N E) := residual_mono N E
  let g := fixedResidualMultiply M E ≫ e.hom
  let h := fixedResidualMultiply N E ≫ n.hom
  let c := pol.hom ≫ g ≫ h
  have ic : Function.Injective (c.app ⊤) :=
    Stacks.AlgebraicGeometry.Modules.injective_app_of_mono c ⊤
  obtain ⟨R,rc,domain,alg,φ,U,V,iu,iv,eval,forms,ker⟩ := system_values q j ci.1 L c ic
  obtain ⟨P,Q,hP,mul⟩ := Ratio.pullback_products s f H
  let A := U.comp P.toLinearMap
  let B := V.comp Q.toLinearMap
  obtain ⟨J,K,ij,ik,ej,hk⟩ := Ratio.lift_products s f H N E n
  obtain ⟨D,G,_,ig,ed,hg⟩ := Ratio.mono_products q M N g
  have id' : D = I := LinearMap.ext fun x => (ed x).trans (app x).symm
  subst D
  obtain ⟨F,hF⟩ := forms_equiv q j ci M pol
  have bxy (x y) : B (productMap s H x y) = A x * A y := by
    change V (Q (productMap s H x y)) = U (P x) * U (P y)
    rw [mul,eval]
  let T := B.comp (K.comp G)
  refine ⟨R,rc,domain,alg,φ,A,B,J,K,T,F,iu.comp P.injective,iv.comp Q.injective,ij,ik,
    (iv.comp Q.injective).comp (ik.comp ig),bxy,hk,?_,?_,ej,hF,ker⟩
  · intro x y
    change B (K (G (productMap q M x y))) = _
    rw [hg,hk,bxy]
  · intro x
    change U (P (J (I x))) = _
    rw [hP,ej,app,← forms]
    exact congrArg U (congrArg (fun z : Γ(M,⊤) => h.app ⊤ (g.app ⊤ z)) (hF x).symm)

end ProjectionData


end FanoThreefolds.PanelE.GenusNineRecognition
