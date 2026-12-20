import FanoThreefolds.NativeGenusNineRecognitionJetProducts

open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open FanoThreefolds.PanelG.RegularCut (cutTwist equationIdeal)
open FanoThreefolds.PanelB.LinearSection (One)

universe u v w
namespace FanoThreefolds.PanelE.GenusNineRecognition
open GenusBound GenusBound.Point GenusBound.Products LowGenus Sym

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
attribute [local instance] recognitionDivisorInvertible
attribute [local instance] PanelG.RegularCut.cutBaseInvertible PanelG.RegularCut.cutTwistInvertible
@[instance_reducible] noncomputable local instance readingTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Y : Scheme.{u}} {m : ℕ}

namespace Leading


variable {R : Type u} [CommRing R] [Algebra k R]

set_option maxHeartbeats 460000 in
private theorem pull_chart (s : Y ⟶ Spec (.of k)) (f : X ⟶ Y) [IsIso f.c]
    (H : Y.Modules) [Stacks.Ample.IsInvertibleModule Y H]
    (A : globalSectionsOverField k s H →ₗ[k] R)
    (B : globalSectionsOverField k s (H ⊗ H) →ₗ[k] R)
    (ib : Function.Injective B) (mul : ∀ x y, B (productMap s H x y) = A x * A y) :
    let P := (Scheme.Modules.pullback f).obj H
    let q := f ≫ s
    ∃ (Q : globalSectionsOverField k s H ≃ₗ[k] globalSectionsOverField k q P)
      (C : globalSectionsOverField k q P →ₗ[k] R)
      (D : globalSectionsOverField k q (P ⊗ P) →ₗ[k] R),
      Function.Injective D ∧ (∀ x, Q x = pullbackSectionTop f H x) ∧
      (∀ x, C (Q x) = A x) ∧
      ∀ x y, D (productMap q P x y) = C x * C y := by
  intro P q
  obtain ⟨Q,T,pull,prod⟩ := Ratio.pullback_products s f H
  let C := A.comp Q.symm.toLinearMap
  let D := B.comp T.symm.toLinearMap
  have cv (x) : C (Q x) = A x := congrArg A (Q.symm_apply_apply x)
  refine ⟨Q,C,D,ib.comp T.symm.injective,pull,cv,?_⟩
  intro x y
  obtain ⟨a,rfl⟩ := Q.surjective x
  obtain ⟨b,rfl⟩ := Q.surjective y
  rw [cv,cv,← prod]
  exact (congrArg B (T.symm_apply_apply _)).trans (mul a b)

set_option maxHeartbeats 770000 in
/-- Restrict the same three multiplication maps to the exceptional plane.
The degree-zero and degree-one kernels consist of the next fixed-factor systems. -/
theorem jet_data [IsIntegral X]
    (s : Y ⟶ Spec (.of k)) (f : X ⟶ Y) [IsIso f.c]
    (H : Y.Modules) [Stacks.Ample.IsInvertibleModule Y H]
    (E : X.IdealSheafData) [IsEffectiveCartierDivisor E]
    (M N : X.Modules) [Stacks.Ample.IsInvertibleModule X M] [Stacks.Ample.IsInvertibleModule X N]
    (e : M ⊗ divisorSheaf E ≅ N)
    (n : N ⊗ divisorSheaf E ≅ (Scheme.Modules.pullback f).obj H)
    (j : Plane k ⟶ X) (tri : j ≫ f ≫ s = projToSpecCoeff k 2) (jd : j.ker = E)
    (ep : (Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback f).obj H) ≅ twist k 0)
    {em : (Scheme.Modules.pullback j).obj M ≅ twist k 2}
    {en : (Scheme.Modules.pullback j).obj N ≅ twist k 1}
    {rm : globalSectionsOverField k (f ≫ s) M →ₗ[k] PlaneForms k 2}
    {rn : globalSectionsOverField k (f ≫ s) N →ₗ[k] PlaneForms k 1}
    (hm : Reads (f ≫ s) j M 2 em rm) (hn : Reads (f ≫ s) j N 1 en rn)
    (kn : ∀ x, rn x = 0 ↔ recognitionRestriction (f ≫ s) N j x = 0)
    (A : globalSectionsOverField k s H →ₗ[k] R)
    (B : globalSectionsOverField k s (H ⊗ H) →ₗ[k] R)
    (ib : Function.Injective B) (mul : ∀ x y, B (productMap s H x y) = A x * A y)
    (I : globalSectionsOverField k (f ≫ s) M →ₗ[k] globalSectionsOverField k (f ≫ s) N)
    (J : globalSectionsOverField k (f ≫ s) N →ₗ[k] globalSectionsOverField k s H)
    (app : ∀ x, I x = (fixedResidualMultiply M E ≫ e.hom).app ⊤ x)
    (ej : ∀ x, pullbackSectionTop f H (J x) = (fixedResidualMultiply N E ≫ n.hom).app ⊤ x)
    (F : globalSectionsOverField k (f ≫ s) M ≃ₗ[k] Seven k) :
    Nonempty (Jets (J.comp (I.comp F.symm.toLinearMap))
      (rm.comp F.symm.toLinearMap) A (I.comp F.symm.toLinearMap) J) := by
  let P : X.Modules := (Scheme.Modules.pullback f).obj H
  let q := f ≫ s
  letI : Stacks.Ample.IsInvertibleModule X P := isInvertible_pullbackObj f H
  letI : Mono (fixedResidualMultiply M E) := fixed_mono M E
  letI : Mono (fixedResidualMultiply N E) := fixed_mono N E
  let h : N ⟶ P := fixedResidualMultiply N E ≫ n.hom
  let g : M ⟶ P := (fixedResidualMultiply M E ≫ e.hom) ≫ h
  letI : Mono h := inferInstanceAs (Mono (fixedResidualMultiply N E ≫ n.hom))
  letI : Mono g := inferInstanceAs (Mono ((fixedResidualMultiply M E ≫ e.hom) ≫ h))
  obtain ⟨Q,C,D,id',pull,cv,prod⟩ := pull_chart s f H A B ib mul
  have hval (x : globalSectionsOverField k q N) : Q (J x) = h.app ⊤ x :=
    (pull (J x)).trans (ej x)
  have hv (x : globalSectionsOverField k q N) : C (h.app ⊤ x) = A (J x) :=
    (congrArg C (hval x).symm).trans (cv (J x))
  have gv (x : globalSectionsOverField k q M) : C (g.app ⊤ x) = A (J (I x)) :=
    (congrArg (fun t : Γ(N,⊤) => C (h.app ⊤ t)) (app x).symm).trans (hv (I x))
  obtain ⟨rp,hp,kp⟩ := read_sections q j tri P 0 ep
  obtain ⟨S0,s0⟩ := mixed_values q j tri hm hp P g (𝟙 P) C D id' prod
  obtain ⟨S1,s1⟩ := mixed_values q j tri hm hn P g h C D id' prod
  obtain ⟨S2,s2⟩ := mixed_values q j tri hm hm P g g C D id' prod
  refine ⟨⟨rp.comp Q.toLinearMap,rn,?_,?_,fun _ => rfl,S0,S1,S2,?_,?_,?_⟩⟩
  · ext x
    change rp (Q x) = 0 ↔ ∃ w, J w = x
    rw [kernel_step q j E jd N P n rp kp (Q x)]
    exact ⟨fun ⟨w,t⟩ => ⟨w,Q.injective ((hval w).trans t)⟩,
      fun ⟨w,t⟩ => ⟨w,(hval w).symm.trans (congrArg Q t)⟩⟩
  · ext x
    change rn x = 0 ↔ ∃ w, I (F.symm w) = x
    rw [kernel_step q j E jd M N e rn kn x]
    refine ⟨fun ⟨w,t⟩ => ⟨F w,?_⟩,fun ⟨w,t⟩ => ⟨F.symm w,(app _).symm.trans t⟩⟩
    rw [F.symm_apply_apply]
    exact (app w).trans t
  · intro x y
    change S0 (A (J (I (F.symm x))) * A y) = (rm (F.symm x)).val * (rp (Q y)).val
    exact (congrArg S0 (congrArg₂ (· * ·) (gv (F.symm x)).symm (cv y).symm)).trans
      (s0 (F.symm x) (Q y))
  · intro x y
    exact (congrArg S1 (congrArg₂ (· * ·) (gv (F.symm x)).symm (hv y).symm)).trans
      (s1 (F.symm x) y)
  · intro x y
    exact (congrArg S2 (congrArg₂ (· * ·) (gv (F.symm x)).symm (gv (F.symm y)).symm)).trans
      (s2 (F.symm x) (F.symm y))

end Leading
end FanoThreefolds.PanelE.GenusNineRecognition
