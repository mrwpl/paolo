import FanoThreefolds.NativeGenusEightRecognitionReconstruction
import FanoThreefolds.NativeGenusEightRecognitionSystemMaps
import FanoThreefolds.NativeGenusEightRecognitionPlaneReading
import FanoThreefolds.NativeGenusEightRecognitionMixedDivision
import FanoThreefolds.NativeGenusEightRecognitionTangentHeight
import FanoThreefolds.NativeGenusEightRecognitionActualEquations

open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf picardClass)
open Stacks.Picard (schemePullbackClassHom schemePullbackClass_comp)
open Stacks.ProjectiveFromSections (GeneratesStalks exists_mem_nvCover_of_generatesStalks)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open MMP.Threefold.Bridges (twistOne)

universe u
namespace FanoThreefolds.PanelE.GenusEightRecognition

open GenusBound GenusBound.Flag GenusBound.Point LowGenus
attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] PanelG.RegularCut.cutBaseInvertible PanelG.RegularCut.cutTwistInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
@[instance_reducible] noncomputable local instance tangentDataTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y : Scheme.{u}} {n : ℕ}

open PanelG.RegularCut (cutTwist)
open GenusBound.Products Pfaffian
open ProjectionData Leading

private theorem on_spanning_products {V W R : Type u}
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [AddCommGroup R] [Module k R]
    (μ : V →ₗ[k] V →ₗ[k] W) (full : ∀ P : Submodule k W, (∀ a b, μ a b ∈ P) → P = ⊤)
    (T D : W →ₗ[k] R) (eq : ∀ a b, T (μ a b) = D (μ a b)) : T = D := by
  have z := full (LinearMap.ker (T - D))
    (fun a b => LinearMap.mem_ker.mpr (sub_eq_zero.mpr (eq a b)))
  exact sub_eq_zero.mp (LinearMap.ker_eq_top.mp z)

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 4096 in
theorem equations_through_projection [IsIntegral X] [IsLocallyNoetherian X]
    [IsIntegral Y] [IsLocallyNoetherian Y]
    (s : Y ⟶ Spec (.of k)) (f : X ⟶ Y) [IsIso f.c]
    (H : Y.Modules) [Stacks.Ample.IsInvertibleModule Y H]
    (div : Division (productMap s H))
    (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 9)) [IsClosedImmersion i]
    (hi : CompletePolarization s i) (ph : cutTwist i 1 ≅ H)
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 5)) [IsProper j]
    (ci : CompletePolarization (f ≫ s) j) (dj : topologicalKrullDim j.image = 3)
    (E : X.IdealSheafData) [IsEffectiveCartierDivisor E]
    (M N : X.Modules) [Stacks.Ample.IsInvertibleModule X M] [Stacks.Ample.IsInvertibleModule X N]
    (e : M ⊗ divisorSheaf E ≅ N)
    (n : N ⊗ divisorSheaf E ≅ (Scheme.Modules.pullback f).obj H)
    (pol : cutTwist j 1 ≅ M)
    (prim : ProductIdentity (productMap (f ≫ s) M))
    (dv : Module.finrank k (globalSectionsOverField k (f ≫ s) M) = 6)
    (dw : Module.finrank k (globalSectionsOverField k (f ≫ s) (M ⊗ M)) = 20)
    (a : Leading.Plane k ⟶ X) (ha : a ≫ (f ≫ s) = projToSpecCoeff k 2)
    (he : a.ker = E)
    (em : (Scheme.Modules.pullback a).obj M ≅ Leading.twist k 2)
    (en : (Scheme.Modules.pullback a).obj N ≅ Leading.twist k 1)
    (rm : globalSectionsOverField k (f ≫ s) M →ₗ[k] PlaneForms k 2)
    (rn : globalSectionsOverField k (f ≫ s) N →ₗ[k] PlaneForms k 1)
    (hm : Reads (f ≫ s) a M 2 em rm) (hn : Reads (f ≫ s) a N 1 en rn)
    (om : Function.Surjective rm) (on' : Function.Surjective rn)
    (kn : ∀ x, rn x = 0 ↔ recognitionRestriction (f ≫ s) N a x = 0) :
    ∃ b : Fin 15 → polyGrading k 9 1, Submodule.span k (Set.range b) = ⊤ ∧
      LinearIndependent k (Slice.equations b) ∧
      ∀ w, PanelG.RegularCut.equationIdeal (Slice.equations b w) ≤ i.ker := by
  let q := f ≫ s
  obtain ⟨I,C,U,ii,app,cdiv,cmul,umul⟩ := mixed_division q a E he M N e
  have li (v) : rn (I v) = 0 := by
    rw [app]
    exact (kn _).mpr (restriction_fixed q a E he M N e v)
  obtain ⟨R,rR,dom,alg,φ,A,B,J,K,T,F,iA,iB,iJ,iK,iT,mul,kprod,tprod,ev,ker⟩ :=
    system_maps s f H j ci E M N e n pol I app
  obtain ⟨S,prod⟩ := read_square q a ha hm
  obtain ⟨S',prod'⟩ := read_square q a ha hn
  obtain ⟨Z,ke,lead⟩ := read_mixed q a ha hm hn
  have top (w x v y z t) (h : productMap s H (J w) (J x) =
      productMap s H (J v) (J y) - productMap s H (J z) (J t)) :
      (rn w).val * (rn x).val = (rn v).val * (rn y).val - (rn z).val * (rn t).val := by
    have h' : productMap q N w x = productMap q N v y - productMap q N z t := by
      apply iK
      rw [map_sub,kprod,kprod,kprod]
      exact h
    have eq := congrArg S' h'
    rwa [map_sub,prod',prod',prod'] at eq
  let D := B.comp (K.comp U)
  have values (x : globalSectionsOverField k q M) (u : globalSectionsOverField k q N) :
      D (mix M N x u) = A (J (I x)) * A (J u) := by
    change B (K (U (mix M N x u))) = _
    rw [umul,kprod,mul]
  have divide (full : ∀ P : Submodule k (globalSectionsOverField k q (M ⊗ M)),
      (∀ x y, productMap q M x y ∈ P) → P = ⊤)
      (b : globalSectionsOverField k q (M ⊗ N)) (h : Z b = 0) : ∃ w, T w = D b := by
    have same := on_spanning_products (productMap q M) full T (D.comp C) (fun x y => by
      rw [LinearMap.comp_apply,cmul,values,tprod])
    obtain ⟨w,hw⟩ := cdiv b ((ke b).mp h)
    exact ⟨w,(LinearMap.congr_fun same w).trans (congrArg D hw)⟩
  let η := j (genericPoint X)
  let p := η.asHomogeneousIdeal.toIdeal
  letI : p.IsPrime := η.isPrime
  have ht : p.height ≤ 2 := tangent_height j dj ci.2.2.1
  have lin : ∀ w ∈ p, w.totalDegree ≤ 1 → w = 0 :=
    lowDegree_zero_of_mem_genericPrime j ci.2.2.1
  obtain ⟨b,tests,van⟩ := Pfaffian.reconstruct
    (B := globalSectionsOverField k q (M ⊗ N)) (productMap s H) div A B iA iB mul
    I J ii iJ rn li on' top (productMap q M) (productMap_comm q M) prim dv dw
    rm S om prod φ p η.asHomogeneousIdeal.isHomogeneous ht lin ker F ev T iT tprod
    (mix M N) D Z values lead divide
  exact Slice.actual_equations s i hi H ph A B iB mul b tests van


end FanoThreefolds.PanelE.GenusEightRecognition
