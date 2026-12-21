import FanoThreefolds.NativeGenusBoundRatioDimension
import FanoThreefolds.NativeGenusBoundProductLift
import FanoThreefolds.PanelECenteredImageCoordinates
import FanoThreefolds.PanelEResidualSmallAmpleHyperplaneCharts
import StacksFrontier.AlgebraicGeometry.SectionProduct.Tensor

/-! Multiplication of sections on a complete embedding can be read on
the affine chart by dividing by the square of the pivot. Changing the
denominator to a member of the subsystem preserves the products. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace
open Stacks.ProjectiveFromSections (resO resT nvOpen eq_div div_smul resM_smul)
open Stacks.ProjectiveChart (subschemeChart)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open FanoThreefolds.PanelB (polarizationProduct)
open FanoThreefolds.PanelB.LinearSection (One)
open FanoThreefolds.PanelE.PointProjAtlas (openCoeffHom)
open FanoThreefolds.PanelG.RegularCut (cutTwist)

universe u v w
namespace FanoThreefolds.PanelE.GenusBound.Ratio
open Point GenericLine LowGenus

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
attribute [local instance] PanelG.RegularCut.cutTwistInvertible PanelG.RegularCut.cutBaseInvertible
@[instance_reducible] noncomputable local instance chartProductTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
variable {k : Type u} [Field k] {Y : Scheme.{u}} {m : ℕ}
    {V : Type v} [AddCommGroup V] [Module k V]
    {W : Type w} [AddCommGroup W] [Module k W]

private def readFrame (q : Y ⟶ Spec (.of k)) (M : Y.Modules)
    [Stacks.Ample.IsInvertibleModule Y M] (s : Γ(M, ⊤)) {U : Y.Opens} (hu : U ≤ nvOpen M s) :
    letI := (openCoeffHom q U).hom.toAlgebra
    globalSectionsOverField k q M →ₗ[k] Γ(Y,U) := by
  letI := (openCoeffHom q U).hom.toAlgebra
  refine { toFun := fun x => Stacks.ProjectiveFromSections.div s hu (resT (L:=M) U x)
           map_add' := ?_
           map_smul' := ?_ }
  · intro x y
    symm
    apply eq_div
    rw [add_smul,div_smul,div_smul]
    exact (map_add (M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom x y).symm
  · intro a x
    symm
    apply eq_div
    let c : Γ(Y,⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ q.appLE ⊤ ⊤ le_top).hom a
    have tri : q.appLE ⊤ ⊤ le_top ≫ Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op =
        q.appLE ⊤ U le_top := q.appLE_map le_top (homOfLE (le_top : U ≤ ⊤)).op
    have scalar : (openCoeffHom q U).hom a = resO (le_top : U ≤ ⊤) c :=
      (ConcreteCategory.congr_hom tri ((Scheme.ΓSpecIso (CommRingCat.of k)).inv a)).symm
    change ((openCoeffHom q U).hom a * Stacks.ProjectiveFromSections.div s hu (resT (L:=M) U x)) •
      resT U s = resT (L:=M) U (c • (show Γ(M,⊤) from x))
    rw [scalar,mul_smul,div_smul]
    exact (resM_smul (le_top : U ≤ ⊤) c (show Γ(M,⊤) from x)).symm

variable [IsIntegral Y] [IsLocallyNoetherian Y]

private theorem readFrame_injective (q : Y ⟶ Spec (.of k)) (M : Y.Modules)
    [Stacks.Ample.IsInvertibleModule Y M] (s : Γ(M, ⊤)) {U : Y.Opens} [hne : Nonempty U]
    (hu : U ≤ nvOpen M s) : Function.Injective (readFrame q M s hu) := by
  letI := (openCoeffHom q U).hom.toAlgebra
  rw [injective_iff_map_eq_zero]
  intro v eq
  have van : resT U (show Γ(M,⊤) from v) = 0 :=
    (div_smul s hu (resT (L:=M) U v)).symm.trans
      ((congrArg (fun a : Γ(Y,U) => a • resT U s) eq).trans (zero_smul _ _))
  by_contra nz
  apply Stacks.AlgebraicGeometry.ReflexiveModules.Γgerm_genericPoint_ne_zero_of_ne_zero
    M (show (show Γ(M,⊤) from v) ≠ 0 from nz)
  have mem : genericPoint Y ∈ U :=
    ((genericPoint_spec Y).mem_open_set_iff U.isOpen).mpr
      ⟨(Classical.choice hne).1,trivial,(Classical.choice hne).2⟩
  have e := M.presheaf.Γgerm_res_apply (i := homOfLE (le_top : U ≤ ⊤))
    (genericPoint Y) mem (show Γ(M,⊤) from v)
  exact e.symm.trans ((congrArg (fun w => M.presheaf.germ U (genericPoint Y) mem w) van).trans
    (map_zero _))

private theorem square_read (q : Y ⟶ Spec (.of k)) (M : Y.Modules)
    [Stacks.Ample.IsInvertibleModule Y M] (s : Γ(M, ⊤)) {U : Y.Opens} [Nonempty U]
    (hu : U ≤ nvOpen M s) :
    letI := (openCoeffHom q U).hom.toAlgebra
    ∃ T : globalSectionsOverField k q (M ⊗ M) →ₗ[k] Γ(Y,U), Function.Injective T ∧
      ∀ x y, T (productMap q M x y) = readFrame q M s hu x * readFrame q M s hu y := by
  letI := (openCoeffHom q U).hom.toAlgebra
  let N : Y.Modules := Scheme.Modules.tensorObj M M
  letI : Stacks.Ample.IsInvertibleModule Y N :=
    inferInstanceAs (Stacks.Ample.IsInvertibleModule Y (Scheme.Modules.tensorObj M M))
  let z : Γ(N,⊤) := polarizationProduct M s s
  have hz : U ≤ nvOpen N z := (le_inf hu hu).trans
    (Stacks.SectionProduct.nvOpen_tensorSectionsAt M M s s).ge
  refine ⟨readFrame q N z hz,readFrame_injective q N z hz,?_⟩
  intro x y
  rw [productMap_apply]
  have eq := Stacks.SectionProduct.map_tensorSectionsAt M M
    (homOfLE (le_top : U ≤ ⊤)) (show Γ(M,⊤) from x) (show Γ(M,⊤) from y)
  exact (congrArg (Stacks.ProjectiveFromSections.div (L := N) z hz) eq).trans
    (Stacks.SectionProduct.div_tensorSectionsAt M M s s hu hu (resT U x) (resT U y))

variable (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k m)) (a : Fin (m+1))

private theorem pivot_read (L : One k m) :
    readFrame (j ≫ projToSpecCoeff k m) (cutTwist j 1) (smallAmplePivotSection j a)
      (smallAmplePivot_open j a).le (restrictForms j 1 L) = normalized j a L.val := by
  let H := cutTwist j 1
  let U := subschemeChart j a
  let P : (AlgebraicGeometry.Proj (polyGrading k m)).Modules := twistingSheaf (polyGrading k m) 1
  let t := degreeSection (polyGrading k m) 1 L
  have eq : resT U (show Γ(H,⊤) from restrictForms j 1 L) =
      normalized j a L.val • resT U (smallAmplePivotSection j a) :=
    (congrArg (fun x : Γ(H,⊤) => resT U x)
      (pullbackGlobalSections_eq_pullbackSectionTop j P t).symm).trans
        (imageLinearForm_on_standardChart j a L)
  exact (eq_div (smallAmplePivotSection j a) (smallAmplePivot_open j a).le eq.symm).symm

variable [Nonempty (subschemeChart j a)]

/-- The comparison is computed with the supplied polarization isomorphism. -/
theorem chart_products (s : Y ⟶ Spec (.of k)) (face : j ≫ projToSpecCoeff k m = s)
    (H : Y.Modules) [Stacks.Ample.IsInvertibleModule Y H] (e : cutTwist j 1 ≅ H) :
    letI := chartAlgebra j a
    ∃ S : globalSectionsOverField k s (H ⊗ H) →ₗ[k] chart j a, Function.Injective S ∧
      ∀ L L' : One k m, S (productMap s H (e.hom.app ⊤ (restrictForms j 1 L))
        (e.hom.app ⊤ (restrictForms j 1 L'))) =
          normalized j a L.val * normalized j a L'.val := by
  subst s
  letI := chartAlgebra j a
  let q := j ≫ projToSpecCoeff k m
  let M := cutTwist j 1
  obtain ⟨R,T,_,inj,acts,prod⟩ := mono_products q H M e.inv
  obtain ⟨D,idD,sq⟩ := square_read q M (smallAmplePivotSection j a) (smallAmplePivot_open j a).le
  let r := readFrame q M (smallAmplePivotSection j a) (smallAmplePivot_open j a).le
  have works (L : One k m) :
      r (R (e.hom.app ⊤ (restrictForms j 1 L))) = normalized j a L.val :=
    (congrArg r ((acts _).trans (Scheme.Modules.app_inv_app e ⊤ (restrictForms j 1 L)))).trans
      (pivot_read j a L)
  refine ⟨D.comp T,idD.comp inj,?_⟩
  intro L L'
  exact (congrArg D (prod _ _)).trans ((sq _ _).trans (congrArg₂ (· * ·) (works L) (works L')))

private theorem square_denominator {A : Type u} [CommRing A] [IsDomain A] [Algebra k A]
    (d : A) (nz : d ≠ 0) :
    ∃ E : A →ₗ[k] Localization.Away d, Function.Injective E ∧
      ∀ x y, E (x * y) = divide k d x * divide k d y := by
  let B := Localization.Away d
  let c : B := IsLocalization.Away.invSelf d
  let E : A →ₗ[k] B := c • divide k d
  have cancel (x : A) : algebraMap A B d * E x = divide k d x := by
    change algebraMap A B d * (c * divide k d x) = _
    rw [← mul_assoc,show algebraMap A B d * c = 1 from IsLocalization.Away.mul_invSelf d,one_mul]
  refine ⟨E,fun x y h => divide_injective (k:=k) nz
    ((cancel x).symm.trans ((congrArg (algebraMap A B d * ·) h).trans (cancel y))),?_⟩
  intro x y
  change c * divide k d (x * y) = _
  rw [divide_apply,divide_apply,divide_apply,map_mul]
  unfold c
  ring

/-- Read an arbitrary product system divided by a nonzero member squared.
Both its linear system and the target of its products may be proper subspaces. -/
theorem normalized_products (s : Y ⟶ Spec (.of k)) (face : j ≫ projToSpecCoeff k m = s)
    (H : Y.Modules) [Stacks.Ample.IsInvertibleModule Y H] (e : cutTwist j 1 ≅ H)
    (f : V →ₗ[k] One k m) (u : V) (nz : normalized j a (f u).val ≠ 0)
    (μ : V →ₗ[k] V →ₗ[k] W) (T : W →ₗ[k] globalSectionsOverField k s (H ⊗ H))
    (inj : Function.Injective T)
    (prod : ∀ x y, T (μ x y) = productMap s H (e.hom.app ⊤ (restrictForms j 1 (f x)))
      (e.hom.app ⊤ (restrictForms j 1 (f y)))) :
    letI := chartAlgebra j a
    ∃ S : W →ₗ[k] Localization.Away (normalized j a (f u).val), Function.Injective S ∧
      ∀ x y, S (μ x y) = ratios j a f u x * ratios j a f u y := by
  letI := chartAlgebra j a
  obtain ⟨D,idD,dprod⟩ := chart_products j a s face H e
  obtain ⟨E,idE,eprod⟩ := square_denominator (k:=k) _ nz
  refine ⟨E.comp (D.comp T),idE.comp (idD.comp inj),?_⟩
  intro x y
  exact (congrArg E ((congrArg D (prod x y)).trans (dprod (f x) (f y)))).trans
    ((eprod _ _).trans (congrArg₂ (· * ·) (ratios_apply j a f u x).symm
      (ratios_apply j a f u y).symm))

end
end FanoThreefolds.PanelE.GenusBound.Ratio
