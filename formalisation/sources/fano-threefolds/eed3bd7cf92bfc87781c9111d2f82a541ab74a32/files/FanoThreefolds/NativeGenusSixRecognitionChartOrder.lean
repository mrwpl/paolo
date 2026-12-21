import FanoThreefolds.NativeGenusTenRecognitionPrimeDivision
import FanoThreefolds.NativeGenusTenRecognitionFormsEquiv
import FanoThreefolds.NativeGenusSixRecognitionTangentSystem
import FanoThreefolds.NativeGenusBoundProductLift
import FanoThreefolds.NativeGenusBoundConicJets
import FanoThreefolds.PanelEAnticanonicalSectionCurve

/-! The pivot trivializes every power on the whole standard open.
At a mark in that open the powers of its maximal ideal give the
section filtration on the blowup. -/

section ChartValues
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
namespace FanoThreefolds.PanelE.GenusSixRecognition
open Stacks.ProjectiveFromSections (resM resM_resT)
open GenusTenRecognition.Leading (mix)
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
end FanoThreefolds.PanelE.GenusSixRecognition
end ChartValues

section ChartOrder

open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf picardClass)
open Stacks.Picard (schemePullbackClassHom schemePullbackClass_comp)
open Stacks.ProjectiveFromSections (GeneratesStalks exists_mem_nvCover_of_generatesStalks)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open MMP.Threefold.Bridges (twistOne)

universe u
namespace FanoThreefolds.PanelE.GenusSixRecognition

open GenusBound GenusBound.Flag GenusBound.Point LowGenus
attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] PanelG.RegularCut.cutBaseInvertible PanelG.RegularCut.cutTwistInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
@[instance_reducible] noncomputable local instance orderTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y : Scheme.{u}} {n : ℕ}



open GenusBound.GenericLine Stacks.ProjectiveChart Opposite
open PanelB.LinearSection (One)
open PanelG.RegularCut (cutTwist equationIdeal)

private theorem power_bound (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p] (r : ℕ)
    (J : Y.IdealSheafData) (U : Y.affineOpens)
    (inside : ⊤ ≤ p ⁻¹ᵁ U.1) (bound : J.ideal U ≤ p.ker.ideal U ^ r) :
    J ≤ p.ker ^ r := by
  classical
  have local_le (y : Y) : ∃ V : Y.affineOpens, y ∈ V.1 ∧ J.ideal V ≤ p.ker.ideal V ^ r := by
    by_cases hy : y ∈ U.1
    · exact ⟨U,hy,bound⟩
    let W : Y.Opens := ⟨(Set.range p)ᶜ,p.isClosedEmbedding.isClosed_range.isOpen_compl⟩
    have hw : y ∈ W := by
      rintro ⟨x,rfl⟩
      exact hy (inside (show x ∈ (⊤ : (Spec (.of k)).Opens) from trivial))
    obtain ⟨V,aff,hit,sub⟩ := exists_isAffineOpen_mem_and_subset hw
    have empty : p ⁻¹ᵁ V = ⊥ := by
      refine le_bot_iff.mp ?_
      intro t ht
      exact sub (show p t ∈ V from ht) ⟨t,rfl⟩
    have top : p.ker.ideal ⟨V,aff⟩ = ⊤ := by
      rw [Scheme.Hom.ker_apply]
      letI : Subsingleton Γ(Spec (.of k),p ⁻¹ᵁ V) :=
        CommRingCat.subsingleton_of_isTerminal ((Spec (.of k)).sheaf.isTerminalOfEqEmpty empty)
      exact eq_top_iff.mpr fun _ _ => RingHom.mem_ker.mpr (Subsingleton.elim _ _)
    exact ⟨⟨V,aff⟩,hit,by rw [top,Ideal.top_pow]; exact le_top⟩
  choose V hV le using local_le
  apply sup_eq_right.mp
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top V
    (eq_top_iff.mpr fun w _ => Opens.mem_iSup.mpr ⟨w,hV w⟩)
  intro y
  rw [Scheme.IdealSheafData.ideal_sup, Pi.sup_apply, Scheme.IdealSheafData.ideal_pow, Pi.pow_apply]
  exact sup_eq_right.mpr (le y)

set_option maxHeartbeats 520000 in
/-- The chart ideal computes order of a hyperplane at the given point.
Away from the chosen chart the point ideal is the unit ideal. -/
theorem hyperplane_power (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k n))
    [IsClosedImmersion j] (a : Fin (n+1)) (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p]
    (inside : ⊤ ≤ p ⁻¹ᵁ subschemeChart j a) (r : ℕ) (l : One k n)
    (ord : normalized j a l.val ∈ p.ker.ideal (affineChart j a) ^ r) :
    zeroScheme Y (cutTwist j 1) (restrictForms j 1 l) ≤ p.ker ^ r := by
  let I := hyperplaneSystem j (fun _ : Unit => l)
  have hi : I ≤ p.ker ^ r := by
    refine power_bound p r I (affineChart j a) inside ?_
    unfold I
    rw [hyperplaneSystem_chart]
    exact Ideal.span_le.mpr (by rintro _ ⟨_,rfl⟩; exact ord)
  let L := ProjectiveSpectrum.Proj.twistingSheaf (polyGrading k n) 1
  let z := ProjectiveSpectrum.Proj.degreeSection (polyGrading k n) 1 l
  have sub : (equationIdeal l).comap j ≤ I :=
    le_iSup (fun _ : Unit => (equationIdeal l).comap j) ()
  have e : pullbackGlobalSections j L z = (show Γ(cutTwist j 1,⊤) from restrictForms j 1 l) :=
    pullbackGlobalSections_eq_pullbackSectionTop j L z
  refine (congrArg (zeroScheme Y (cutTwist j 1)) e.symm).le.trans ?_
  exact (Stacks.Divisors.zeroScheme_pullback j L z).le.trans (sub.trans hi)

set_option maxHeartbeats 900000 in
/-- Chart forms with order at least r lift to sections of the residual
line bundle. The comparison is injective on the full space of sections. -/
theorem chart_order [IsIntegral Y] (s : Y ⟶ Spec (.of k))
    [variety : IsProjectiveVariety k s] [Smooth s] (dim : topologicalKrullDim Y = 3)
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k n)) [IsClosedImmersion j]
    (comp : CompletePolarization s j) (a : Fin (n+1))
    (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p] (nz : p.ker ≠ ⊥)
    (inside : ⊤ ≤ p ⁻¹ᵁ subschemeChart j a) (r : ℕ) :
    letI := chartAlgebra j a
    letI := PanelG.threefoldAnticanonicalInvertible s dim
    let h := pointLineClass (sheafDual (canonicalBundle s))
    let b := markedClass p h 1 r
    let q := blowUpToBase p.ker ≫ s
    ∀ L : One k n →ₗ[k] chart j a, Function.Injective L →
      (∀ x, L x = normalized j a x.val) →
      ∃ A : globalSectionsOverField k q (picardRep b) →ₗ[k] chart j a,
        Function.Injective A ∧ LinearMap.range A ≤ LinearMap.range L ∧
        (∀ z ∈ LinearMap.range L, z ∈ p.ker.ideal (affineChart j a) ^ r →
          z ∈ LinearMap.range A) ∧
        (Module.finrank k (LinearMap.range A) : ℤ) = sections q b := by
  letI := chartAlgebra j a
  let H := sheafDual (canonicalBundle s)
  letI invH : Stacks.Ample.IsInvertibleModule Y H := PanelG.threefoldAnticanonicalInvertible s dim
  intro h b q L inj ev
  let f := blowUpToBase p.ker
  let E := exceptionalIdeal p.ker
  let M := picardRep b
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian Y := {}
  letI : IsNormal Y := isNormal_of_isRegular Y (isRegular_of_smooth_over_field s)
  letI : IsIntegral (blowUp p.ker) := isIntegral_blowUp p.ker nz
  letI : IsIso f.c := isIso_c_blowUpToBase_of_isNormal p.ker nz
  letI : Stacks.Ample.IsInvertibleModule _ M := isInvertible_picardRep b
  letI cart : IsEffectiveCartierDivisor E := Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal p.ker
  letI : IsEffectiveCartierDivisor (E^r) := Stacks.Divisors.isEffectiveCartierDivisor_pow cart r
  have cls : pointLineClass M = schemePullbackClassHom f h - (r : ℤ) • picardClass E :=
    (picardClass_picardRep b).trans
      (congrArg (· - (r : ℤ) • picardClass E) (one_smul ℤ (schemePullbackClassHom f h)))
  obtain ⟨pol⟩ := comp.2.1
  let P := cutTwist j 1
  letI iP : Stacks.Ample.IsInvertibleModule Y P := PanelG.RegularCut.cutTwistInvertible j 1
  obtain ⟨e⟩ := Conic.residual_iso f E H r M cls
  let c : M ⊗ divisorSheaf (E^r) ≅ (Scheme.Modules.pullback f).obj P :=
    e ≪≫ (Scheme.Modules.pullback f).mapIso pol.symm
  obtain ⟨R,_,ir,_,acts,_⟩ := Ratio.lift_products s f P M (E^r) c
  obtain ⟨F,hF⟩ := GenusTenRecognition.forms_equiv s j comp P (Iso.refl _)
  let A := L.comp (F.toLinearMap.comp R)
  refine ⟨A,inj.comp (F.injective.comp ir),?_,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨F (R x),rfl⟩
  · rintro _ ⟨x,rfl⟩ ord
    rw [ev] at ord
    have hx := hyperplane_power j a p inside r x ord
    let G := (Scheme.Modules.pullback f).obj P
    letI : Stacks.Ample.IsInvertibleModule _ G := isInvertible_pullbackObj f P
    let z : globalSectionsOverField k s P := F.symm x
    have val : (show Γ(P,⊤) from restrictForms j 1 x) = (show Γ(P,⊤) from z) := by
      have h := hF z
      rw [show F z = x from F.apply_symm_apply x] at h
      exact h
    have inc : zeroScheme (blowUp p.ker) G (pullbackGlobalSections f P z) ≤ E^r := by
      refine (Stacks.Divisors.zeroScheme_pullback f P z).le.trans ?_
      have sub : zeroScheme Y P z ≤ p.ker ^ r :=
        (congrArg (zeroScheme Y P) val.symm).le.trans hx
      exact (Scheme.IdealSheafData.comap_mono f sub).trans_eq (Stacks.IdealSheaf.comap_pow _ _ _)
    obtain ⟨w,hw⟩ := (divide_cartier M G (E^r) c).2 _ inc
    have bij : Function.Bijective (recognitionRestriction s P f) :=
      Scheme.Modules.bijective_pullbackGlobalSection_of_isIso_c f P
    have eq : R w = z := bij.1
      ((acts w).trans (hw.trans (pullbackGlobalSections_eq_pullbackSectionTop f P z)))
    refine ⟨w,?_⟩
    exact congrArg L ((congrArg F eq).trans (F.apply_symm_apply x))
  · have ia : Function.Injective A := inj.comp (F.injective.comp ir)
    rw [LinearMap.finrank_range_of_inj ia]
    have hb : pointLineClass M = b := picardClass_picardRep _
    exact (sections_global q M inferInstance).symm.trans (congrArg (sections q) hb)

end FanoThreefolds.PanelE.GenusSixRecognition

end ChartOrder
