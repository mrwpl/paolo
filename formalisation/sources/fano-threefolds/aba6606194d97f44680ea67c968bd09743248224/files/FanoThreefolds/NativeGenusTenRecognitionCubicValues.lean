import FanoThreefolds.NativeGenusTenRecognitionChartPrime
import FanoThreefolds.NativeGenusTenRecognitionMixedLeading
import FanoThreefolds.NativeGenusTenRecognitionSpace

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
namespace FanoThreefolds.PanelE.GenusTenRecognition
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

private theorem change_frame {H M : Y.Modules} (e : H ⟶ M) (U : Y.Opens) (x y : Γ(H,⊤))
    (c : Γ(Y,U)) (rel : resT U x = c • resT U y) :
    resT U (e.app ⊤ x) = c • resT U (e.app ⊤ y) := by
  have nat (v : Γ(H,⊤)) : e.app U (resT U v) = resT U (e.app ⊤ v) :=
    PresheafOfModules.naturality_apply e.val (homOfLE (le_top : U ≤ ⊤)).op v
  exact (nat x).symm.trans ((congrArg (fun w : Γ(H,U) => e.app U w) rel).trans
    ((Scheme.Modules.Hom.app_smul e c (resT U y)).trans
      (congrArg (fun w : Γ(M,U) => c • w) (nat y))))


set_option maxHeartbeats 1050000 in
/-- Simultaneous scalar evaluations for the large system and an arbitrary
proper subsystem with a fixed divisor, including all its homogeneous relations. -/
theorem cubic_values (s : Y ⟶ Spec (.of k)) (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k m))
    [IsProper j] (tri : j ≫ projToSpecCoeff k m = s)
    (H : Y.Modules) [Stacks.Ample.IsInvertibleModule Y H]
    (g : cutTwist j 1 ⟶ H) (inj : Function.Injective (g.app ⊤)) :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra k R)
      (φ : MvPolynomial (Fin (m+1)) k →ₐ[k] R)
      (A : globalSectionsOverField k s H →ₗ[k] R)
      (B : globalSectionsOverField k s (H ⊗ H) →ₗ[k] R)
      (C : globalSectionsOverField k s ((H ⊗ H) ⊗ H) →ₗ[k] R),
      Function.Injective A ∧ Function.Injective B ∧ Function.Injective C ∧
      (∀ x y, B (productMap s H x y) = A x * A y) ∧
      (∀ x y, C (mix (H ⊗ H) H x y) = B x * A y) ∧
      (∀ L : One k m, A (g.app ⊤ (restrictForms j 1 L)) = φ L.val) ∧
      ∀ d (F : polyGrading k m d), φ F.val = 0 ↔
        F.val ∈ (j (genericPoint Y)).asHomogeneousIdeal := by
  subst s
  let q := j ≫ projToSpecCoeff k m
  let M := cutTwist j 1
  have covered : genericPoint Y ∈ ⨆ i, subschemeChart j i := by
    rw [iSup_subschemeChart_eq_top]
    trivial
  obtain ⟨a,ha⟩ := Opens.mem_iSup.mp covered
  let V := subschemeChart j a
  letI : Nonempty V := ⟨⟨genericPoint Y,ha⟩⟩
  let p : Γ(M,⊤) := smallAmplePivotSection j a
  let t : Γ(H,⊤) := g.app ⊤ p
  have ne : t ≠ 0 := by
    intro h
    have zero : p = 0 := inj (h.trans (map_zero (g.app ⊤).hom).symm)
    have inside : genericPoint Y ∈ Stacks.Ample.nonvanishingLocus M p :=
      (smallAmplePivot_open j a).le ha
    rw [zero,Stacks.Ample.nonvanishingLocus_zero] at inside
    exact inside
  let U := V ⊓ nvOpen H t
  let hv : U ≤ V := inf_le_left
  let ht : U ≤ nvOpen H t := inf_le_right
  letI : Nonempty U := ⟨⟨genericPoint Y,ha,Ratio.generic_nonvanishing H t ne⟩⟩
  letI := (openCoeffHom q U).hom.toAlgebra
  obtain ⟨φ,ev,ker⟩ := chart_prime j a U hv
  obtain ⟨B,D,injB,injD,mul,triple⟩ := cubic_read q H t ht
  refine ⟨Γ(Y,U),inferInstance,inferInstance,inferInstance,φ,readFrame q H t ht,B,D,
    readFrame_injective q H t ht,injB,injD,mul,triple,?_,ker⟩
  intro L
  let P := twistingSheaf (polyGrading k m) 1
  let z := degreeSection (polyGrading k m) 1 L
  have eq : resT V (show Γ(M,⊤) from restrictForms j 1 L) =
      normalized j a L.val • resT V p :=
    (congrArg (fun x : Γ(M,⊤) => resT V x)
      (pullbackGlobalSections_eq_pullbackSectionTop j P z).symm).trans
        (imageLinearForm_on_standardChart j a L)
  have big := change_frame g V _ p _ eq
  have small := congrArg (fun x : Γ(H,V) => resM hv x) big
  dsimp only at small
  rw [resM_resT,resM_smul,resM_resT] at small
  rw [ev]
  exact (eq_div t ht small.symm).symm

end

end Reading
end FanoThreefolds.PanelE.GenusTenRecognition
