import FanoThreefolds.NativeGenusSevenRecognitionChartPrime
import FanoThreefolds.NativeGenusSevenRecognitionMixedLeading
import FanoThreefolds.NativeGenusSevenRecognitionSpace

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace
open Stacks.ProjectiveFromSections (resO resT nvOpen eq_div div_smul resM_smul)
open Stacks.ProjectiveChart (subschemeChart iSup_subschemeChart_eq_top)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open FanoThreefolds.PanelB (polarizationProduct)
open FanoThreefolds.PanelB.LinearSection (One)
open FanoThreefolds.PanelE.PointProjAtlas (openCoeffHom)
open FanoThreefolds.PanelG.RegularCut (cutTwist)

universe u v w
namespace FanoThreefolds.PanelE.GenusSevenRecognition
open Stacks.ProjectiveFromSections (resM resM_resT)
open Leading (mix)
namespace Reading
open GenusBound GenusBound.Point GenusBound.GenericLine LowGenus

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
attribute [local instance] PanelG.RegularCut.cutTwistInvertible PanelG.RegularCut.cutBaseInvertible
@[instance_reducible] noncomputable local instance subsystemProductTensor (X : Scheme.{u}) :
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

private theorem mixed_read (q : Y ⟶ Spec (.of k)) (L M : Y.Modules)
    [Stacks.Ample.IsInvertibleModule Y L] [Stacks.Ample.IsInvertibleModule Y M]
    (s : Γ(L,⊤)) (t : Γ(M,⊤)) {U : Y.Opens} [Nonempty U]
    (hs : U ≤ nvOpen L s) (ht : U ≤ nvOpen M t)
    [Stacks.Ample.IsInvertibleModule Y (L ⊗ M)]
    (h : U ≤ nvOpen (L ⊗ M) (mix L M s t)) :
    letI := (openCoeffHom q U).hom.toAlgebra
    ∀ x y, readFrame q (L ⊗ M) (mix L M s t) h (mix L M x y) =
      readFrame q L s hs x * readFrame q M t ht y := by
  letI := (openCoeffHom q U).hom.toAlgebra
  intro x y
  let N : Y.Modules := Scheme.Modules.tensorObj L M
  let z : Γ(N,⊤) := mix L M s t
  have eq := Stacks.SectionProduct.map_tensorSectionsAt L M
    (homOfLE (le_top : U ≤ ⊤)) x y
  exact (congrArg (Stacks.ProjectiveFromSections.div (L := N) z h) eq).trans
    (Stacks.SectionProduct.div_tensorSectionsAt L M s t hs ht (resT U x) (resT U y))

set_option maxHeartbeats 600000 in
private theorem cubic_read (q : Y ⟶ Spec (.of k)) (H : Y.Modules)
    [ih : Stacks.Ample.IsInvertibleModule Y H] (s : Γ(H,⊤)) {U : Y.Opens} [Nonempty U]
    (hu : U ≤ nvOpen H s) :
    letI := (openCoeffHom q U).hom.toAlgebra
    ∃ (B : globalSectionsOverField k q (H ⊗ H) →ₗ[k] Γ(Y,U))
      (C : globalSectionsOverField k q ((H ⊗ H) ⊗ H) →ₗ[k] Γ(Y,U)),
      Function.Injective B ∧ Function.Injective C ∧
      (∀ x y, B (productMap q H x y) = readFrame q H s hu x * readFrame q H s hu y) ∧
      ∀ x y, C (mix (H ⊗ H) H x y) = B x * readFrame q H s hu y := by
  letI := (openCoeffHom q U).hom.toAlgebra
  let N : Y.Modules := Scheme.Modules.tensorObj H H
  letI iN : Stacks.Ample.IsInvertibleModule Y N :=
    inferInstanceAs (Stacks.Ample.IsInvertibleModule Y (Scheme.Modules.tensorObj H H))
  let T : Y.Modules := Scheme.Modules.tensorObj N H
  letI iT : Stacks.Ample.IsInvertibleModule Y T :=
    inferInstanceAs (Stacks.Ample.IsInvertibleModule Y (Scheme.Modules.tensorObj N H))
  let t : Γ(N,⊤) := mix H H s s
  let z : Γ(T,⊤) := mix N H t s
  have ht : U ≤ nvOpen N t := (le_inf hu hu).trans
    (Stacks.SectionProduct.nvOpen_tensorSectionsAt H H s s).ge
  have hz : U ≤ nvOpen T z := (le_inf ht hu).trans
    (Stacks.SectionProduct.nvOpen_tensorSectionsAt N H t s).ge
  refine ⟨readFrame q N t ht,readFrame q T z hz,readFrame_injective q N t ht,
    readFrame_injective q T z hz,?_,mixed_read q N H t s ht hu hz⟩
  intro x y
  rw [productMap_apply]
  exact mixed_read q H H s s hu hu ht x y

set_option maxHeartbeats 800000 in
/-- Read the complete system and both of its next graded pieces on the
specified standard affine chart. The pivot trivializes all three powers. -/
theorem cubic_values (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k m))
    [IsClosedImmersion j] (a : Fin (m+1)) [Nonempty (subschemeChart j a)] :
    letI := chartAlgebra j a
    let q := j ≫ projToSpecCoeff k m
    let M := cutTwist j 1
    ∃ (A : globalSectionsOverField k q M →ₗ[k] chart j a)
      (B : globalSectionsOverField k q (M ⊗ M) →ₗ[k] chart j a)
      (C : globalSectionsOverField k q ((M ⊗ M) ⊗ M) →ₗ[k] chart j a),
      Function.Injective A ∧ Function.Injective B ∧ Function.Injective C ∧
      (∀ x y, B (productMap q M x y) = A x * A y) ∧
      (∀ x y, C (mix (M ⊗ M) M x y) = B x * A y) ∧
      ∀ L : One k m, A (restrictForms j 1 L) = normalized j a L.val := by
  letI := chartAlgebra j a
  intro q M
  let V := subschemeChart j a
  let p : Γ(M,⊤) := smallAmplePivotSection j a
  have hp : V ≤ nvOpen M p := (smallAmplePivot_open j a).le
  obtain ⟨B,D,injB,injD,mul,triple⟩ := cubic_read q M p hp
  refine ⟨readFrame q M p hp,B,D,readFrame_injective q M p hp,injB,injD,mul,triple,?_⟩
  intro L
  let P := twistingSheaf (polyGrading k m) 1
  let z := degreeSection (polyGrading k m) 1 L
  have eq : resT V (show Γ(M,⊤) from restrictForms j 1 L) =
      normalized j a L.val • resT V p :=
    (congrArg (fun x : Γ(M,⊤) => resT V x)
      (pullbackGlobalSections_eq_pullbackSectionTop j P z).symm).trans
        (imageLinearForm_on_standardChart j a L)
  exact (eq_div p hp eq.symm).symm

end

end Reading
end FanoThreefolds.PanelE.GenusSevenRecognition
