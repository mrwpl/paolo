import FanoThreefolds.NativeGenusSevenRecognitionTarget
import FanoThreefolds.NativeGenusBoundCubicRestriction
import FanoThreefolds.APILowGenusRingsUnit03


open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.Picard (schemePullbackClassHom)
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf picardClass)
open ProjectiveSpectrum.Proj (twistingSheaf twistTensorIsoTwist degreeSection)
open FanoThreefolds.PanelB (polarizationProduct)

universe u
namespace FanoThreefolds.PanelE.GenusSevenRecognition
open GenusBound GenusBound.Point GenusBound.Products GenusBound.Flag

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
attribute [local instance] recognitionDivisorInvertible PanelG.RegularCut.cutBaseInvertible
@[instance_reducible] noncomputable local instance mixedTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Y Z : Scheme.{u}}

namespace Leading

noncomputable abbrev mix {Y : Scheme.{u}} (F G : Y.Modules)
    (x : Γ(F,⊤)) (y : Γ(G,⊤)) : Γ(F ⊗ G,⊤) :=
  Stacks.SheafOfModules.tensorSectionsAt Y.sheaf.obj Y.ringCatSheaf.property (op ⊤) F G x y

private theorem pull_tensor {X Y : Scheme.{u}} (j : X ⟶ Y) (L M : Y.Modules)
    (a : Γ(L, ⊤)) (b : Γ(M, ⊤)) :
    (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso j L M).hom.app ⊤
      (pullbackSectionTop j (L ⊗ M) (mix L M a b)) =
    mix ((Scheme.Modules.pullback j).obj L) ((Scheme.Modules.pullback j).obj M)
      (pullbackSectionTop j L a) (pullbackSectionTop j M b) := by
  let c := Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso j L M
  let A := (Scheme.Modules.pullback j).obj L
  let B := (Scheme.Modules.pullback j).obj M
  exact (congrArg (fun z : Γ((Scheme.Modules.pullback j).obj (L ⊗ M), ⊤) => c.hom.app ⊤ z)
      (pullbackGlobalSections_eq_pullbackSectionTop j (L ⊗ M) (mix L M a b)).symm).trans
    ((Stacks.PullbackTensorIso.pullbackGlobalSections_tensorSectionsAt j L M a b).trans
      (congrArg₂ (mix A B) (pullbackGlobalSections_eq_pullbackSectionTop j L a)
        (pullbackGlobalSections_eq_pullbackSectionTop j M b)))

set_option maxHeartbeats 600000 in
private theorem ambient_product {N : ℕ} (k : Type u) [Field k] (n m : ℕ)
    (a : polyGrading k N n) (b : polyGrading k N m) :
    let A := polyGrading k N
    let P := AlgebraicGeometry.Proj A
    let T : ℤ → P.Modules := twistingSheaf A
    let e := twistTensorIsoTwist A (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin (N+1)) k)
      n m (n+m : ℕ) (Nat.cast_add n m).symm
    e.hom.app ⊤ (mix (Y := P) (T n) (T m) (degreeSection A n a) (degreeSection A m b)) =
      degreeSection A (n+m) ⟨a.val*b.val,SetLike.mul_mem_graded a.property b.property⟩ := by
  intro A P T e
  let ab : A (n + m) := ⟨a.val*b.val,SetLike.mul_mem_graded a.property b.property⟩
  let w := Stacks.AlgebraicGeometry.TwistTensor.mulSection A (n : ℤ) (m : ℤ)
    (op (⊤ : P.Opens)) (degreeSection A n a) (degreeSection A m b)
  let τ := eqToHom (congrArg (Stacks.AlgebraicGeometry.TwistTensor.twist A) (Nat.cast_add n m).symm)
  have key : e.hom.app ⊤ (mix (Y := P) (T n) (T m) (degreeSection A n a) (degreeSection A m b))
      = τ.val.app (op (⊤ : P.Opens)) w := rfl
  exact key.trans (Stacks.AlgebraicGeometry.TwistTensor.mulSection_degreeSection A n m a b ab rfl)


noncomputable abbrev Plane (k : Type u) [Field k] := AlgebraicGeometry.Proj (polyGrading k 2)
noncomputable abbrev twist (k : Type u) [Field k] (d : ℕ) : (Plane k).Modules :=
  twistingSheaf (polyGrading k 2) (d : ℤ)

private theorem coordinates (q : Plane k ⟶ Spec (.of k))
    (hq : q = projToSpecCoeff k 2) (n : ℕ) :
    ∃ E : globalSectionsOverField k q (twist k n) ≃ₗ[k] PlaneForms k n,
      ∀ x, degreeSection (polyGrading k 2) n (E x) = x := by
  subst q
  let U : PlaneForms k n ≃ₗ[k] globalSectionsOverField k (projToSpecCoeff k 2) (twist k n) :=
    LinearEquiv.ofBijective (LowGenus.formSection k 2 n)
      (Stacks.ProjectiveSpace.Cohomology.bijective_degreeSection_mvPolynomial k 2 n)
  exact ⟨U.symm, U.apply_symm_apply⟩

noncomputable def productIso (j : Plane k ⟶ X) (L M : X.Modules) (n m : ℕ)
    (e : (Scheme.Modules.pullback j).obj L ≅ twist k n)
    (f : (Scheme.Modules.pullback j).obj M ≅ twist k m) :
    (Scheme.Modules.pullback j).obj (L ⊗ M) ≅ twist k (n+m) :=
  Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso j L M ≪≫
    (e ⊗ᵢ f) ≪≫ twistTensorIsoTwist (polyGrading k 2)
      (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 3) k)
      n m (n+m : ℕ) (Nat.cast_add n m).symm

def Reads (q : X ⟶ Spec (.of k)) (j : Plane k ⟶ X)
    (L : X.Modules) (n : ℕ) (e : (Scheme.Modules.pullback j).obj L ≅ twist k n)
    (R : globalSectionsOverField k q L →ₗ[k] PlaneForms k n) : Prop :=
  ∀ x, degreeSection (polyGrading k 2) n (R x) = e.hom.app ⊤ (pullbackSectionTop j L x)

set_option maxHeartbeats 480000 in
theorem read_sections (q : X ⟶ Spec (.of k)) (j : Plane k ⟶ X)
    (hq : j ≫ q = projToSpecCoeff k 2)
    (L : X.Modules) (n : ℕ) (e : (Scheme.Modules.pullback j).obj L ≅ twist k n) :
    ∃ R : globalSectionsOverField k q L →ₗ[k] PlaneForms k n, Reads q j L n e R ∧
      ∀ x, R x = 0 ↔ recognitionRestriction q L j x = 0 := by
  obtain ⟨E,ev⟩ := coordinates _ hq n
  let u := (globalSectionsOverFieldMap k (j ≫ q) e.hom).hom
  let r := u.comp (recognitionRestriction q L j)
  refine ⟨E.toLinearMap.comp r, fun x => ev (r x), fun x => ?_⟩
  have inj : Function.Injective u := fun _ _ h => Scheme.Modules.hom_app_injective e (op ⊤) h
  change E (u (recognitionRestriction q L j x)) = 0 ↔ _
  exact E.map_eq_zero_iff.trans ⟨fun h => inj (h.trans (map_zero u).symm),
    fun h => (congrArg u h).trans (map_zero u)⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 620000 in
theorem read_product (q : X ⟶ Spec (.of k)) (j : Plane k ⟶ X)
    {L M : X.Modules} {n m : ℕ}
    {e : (Scheme.Modules.pullback j).obj L ≅ twist k n}
    {f : (Scheme.Modules.pullback j).obj M ≅ twist k m}
    {R : globalSectionsOverField k q L →ₗ[k] PlaneForms k n}
    {S : globalSectionsOverField k q M →ₗ[k] PlaneForms k m}
    {T : globalSectionsOverField k q (L ⊗ M) →ₗ[k] PlaneForms k (n+m)}
    (hr : Reads q j L n e R) (hs : Reads q j M m f S)
    (ht : Reads q j (L ⊗ M) (n+m) (productIso j L M n m e f) T)
    (x : globalSectionsOverField k q L) (y : globalSectionsOverField k q M) :
    (T (mix L M x y)).val = (R x).val * (S y).val := by
  let P := Plane k
  let A := polyGrading k 2
  let B := (Scheme.Modules.pullback j).obj L
  let D := (Scheme.Modules.pullback j).obj M
  let U := twistTensorIsoTwist A (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 3) k)
    n m (n+m : ℕ) (Nat.cast_add n m).symm
  let a := pullbackSectionTop j L x
  let b := pullbackSectionTop j M y
  let z : A (n+m) := ⟨(R x).val*(S y).val,SetLike.mul_mem_graded (R x).property (S y).property⟩
  have mixmap : (e ⊗ᵢ f).hom.app ⊤ (mix B D a b) =
      mix (twist k n) (twist k m) (degreeSection A n (R x)) (degreeSection A m (S y)) := by
    unfold A
    rw [hr x,hs y]
    exact Stacks.SheafOfModules.tensorSections_tensorMapAt P.sheaf.obj P.ringCatSheaf.property
      (op ⊤) B _ D _ e.hom f.hom a b
  have value : degreeSection A (n+m) (T (mix L M x y)) = degreeSection A (n+m) z := by
    refine (ht (mix L M x y)).trans ?_
    refine (congrArg (fun c => U.hom.app ⊤ ((e ⊗ᵢ f).hom.app ⊤ c))
      (pull_tensor j L M x y)).trans ?_
    exact (congrArg (U.hom.app ⊤) mixmap).trans (ambient_product (N := 2) k n m (R x) (S y))
  exact congrArg Subtype.val
    (Stacks.ProjectiveSpace.Cohomology.injective_degreeSection k 2 (n+m) value)

set_option maxHeartbeats 480000 in
theorem restriction_fixed [IsIntegral X] (q : X ⟶ Spec (.of k))
    (j : Z ⟶ X) (D : X.IdealSheafData) [IsEffectiveCartierDivisor D] (jd : j.ker = D)
    (M N : X.Modules) [im : Stacks.Ample.IsInvertibleModule X M]
    [inv : Stacks.Ample.IsInvertibleModule X N] (e : M ⊗ divisorSheaf D ≅ N)
    (x : globalSectionsOverField k q M) :
    recognitionRestriction q N j ((fixedResidualMultiply M D ≫ e.hom).app ⊤ x) = 0 := by
  by_cases h : x = 0
  · rw [h]
    have hz : (fixedResidualMultiply M D ≫ e.hom).app ⊤ 0 = 0 :=
      map_zero ((fixedResidualMultiply M D ≫ e.hom).app ⊤).hom
    exact (congrArg (recognitionRestriction q N j) hz).trans (map_zero (recognitionRestriction q N j))
  let b := (fixedResidualMultiply M D ≫ e.hom).app ⊤ x
  have rel : zeroScheme X N b ≤ D := by
    rw [show zeroScheme X N b = D * zeroScheme X M x from fixedResidual_zeroScheme_mul M N D e x h]
    exact fun _ => Ideal.mul_le_left
  refine (pullbackGlobalSections_eq_pullbackSectionTop j N b).symm.trans ?_
  apply (pullbackSection_eq_zero_iff_factorsThrough_zeroScheme X N b j).mpr
  rw [factorsThrough_ideal_iff_ideal_le_ker,jd]
  exact rel

set_option maxHeartbeats 630000 in
theorem read_mixed (q : X ⟶ Spec (.of k)) (j : Plane k ⟶ X)
    (hq : j ≫ q = projToSpecCoeff k 2)
    {L M : X.Modules} {n m : ℕ}
    {e : (Scheme.Modules.pullback j).obj L ≅ twist k n}
    {f : (Scheme.Modules.pullback j).obj M ≅ twist k m}
    {R : globalSectionsOverField k q L →ₗ[k] PlaneForms k n}
    {S : globalSectionsOverField k q M →ₗ[k] PlaneForms k m}
    (hr : Reads q j L n e R) (hs : Reads q j M m f S) :
    ∃ T : globalSectionsOverField k q (L ⊗ M) →ₗ[k] MvPolynomial (Fin 3) k,
      (∀ w, T w = 0 ↔ recognitionRestriction q (L ⊗ M) j w = 0) ∧
      ∀ x y, T (mix L M x y) = (R x).val * (S y).val := by
  obtain ⟨P,hp,kp⟩ := read_sections q j hq (L ⊗ M) (n+m) (productIso j L M n m e f)
  refine ⟨(polyGrading k 2 (n+m)).subtype.comp P, fun w => ?_, read_product q j hr hs hp⟩
  exact (show (P w).val = 0 ↔ P w = 0 from ⟨fun h => Subtype.ext h,
    fun h => congrArg Subtype.val h⟩).trans (kp w)

theorem read_square (q : X ⟶ Spec (.of k)) (j : Plane k ⟶ X)
    (hq : j ≫ q = projToSpecCoeff k 2)
    {L : X.Modules} [Stacks.Ample.IsInvertibleModule X L] {n : ℕ}
    {e : (Scheme.Modules.pullback j).obj L ≅ twist k n}
    {R : globalSectionsOverField k q L →ₗ[k] PlaneForms k n}
    (hr : Reads q j L n e R) :
    ∃ T : globalSectionsOverField k q (L ⊗ L) →ₗ[k] MvPolynomial (Fin 3) k,
      ∀ x y, T (productMap q L x y) = (R x).val * (R y).val := by
  obtain ⟨T,_,h⟩ := read_mixed q j hq hr hr
  refine ⟨T,fun x y => ?_⟩
  rw [productMap_apply]
  exact h x y

end Leading


end FanoThreefolds.PanelE.GenusSevenRecognition
