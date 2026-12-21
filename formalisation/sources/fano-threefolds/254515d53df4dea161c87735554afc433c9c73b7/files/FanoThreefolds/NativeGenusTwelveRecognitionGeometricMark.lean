import FanoThreefolds.NativeGenusTwelveRecognitionMarkedBounds
import FanoThreefolds.NativeGenusTenRecognitionFormsEquiv
import FanoThreefolds.NativeGenusBoundProductLift
import FanoThreefolds.NativeGenusTwelveRecognitionIntrinsic
import FanoThreefolds.NativeGenusTenRecognitionMixedLeading
import FanoThreefolds.NativeGenusTenRecognitionChartPrime
import FanoThreefolds.PanelEAnticanonicalSectionCurve
import FanoThreefolds.NativeGenusTwelveRecognitionJetCalculus
import FanoThreefolds.NativeGenusBoundConicJets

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
namespace FanoThreefolds.PanelE.GenusTwelveRecognition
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
end FanoThreefolds.PanelE.GenusTwelveRecognition

end ChartValues

section MarkedPoint

open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf picardClass)
open Stacks.Picard (schemePullbackClassHom schemePullbackClass_comp)
open Stacks.ProjectiveFromSections (GeneratesStalks exists_mem_nvCover_of_generatesStalks)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open MMP.Threefold.Bridges (twistOne)

universe u
namespace FanoThreefolds.PanelE.GenusTwelveRecognition

open GenusBound GenusBound.Flag GenusBound.Point LowGenus
attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] PanelG.RegularCut.cutBaseInvertible PanelG.RegularCut.cutTwistInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
@[instance_reducible] noncomputable local instance markedPointTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y : Scheme.{u}} {n : ℕ}



open Stacks.ProjectiveChart MvPolynomial
open GenusBound.Projection GenusBound.GenericLine

private theorem restrict_reflects_zero {T : Scheme.{u}} {U : T.Opens}
    (h : ⊤ ≤ U) (r : Γ(T,U)) : T.presheaf.map (homOfLE h).op r = 0 ↔ r = 0 := by
  letI : IsIso (homOfLE h) := ⟨⟨homOfLE le_top,Subsingleton.elim _ _,Subsingleton.elim _ _⟩⟩
  exact map_eq_zero_iff (T.presheaf.map (homOfLE h).op).hom
    (ConcreteCategory.bijective_of_isIso (T.presheaf.map (homOfLE h).op)).1

private theorem evaluate_zero_iff (p : Spec (.of k) ⟶ Y) (U : Y.Opens) (inside : ⊤ ≤ p ⁻¹ᵁ U) (r : Γ(Y,U)) :
    (p.appLE U ⊤ inside ≫ (Scheme.ΓSpecIso (.of k)).hom).hom r = 0 ↔ p.app U r = 0 := by
  let e := Scheme.ΓSpecIso (.of k)
  exact (map_eq_zero_iff e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom).1).trans
    (restrict_reflects_zero inside (p.app U r))


set_option maxHeartbeats 800000 in
/-- One principal open supports all further choices of the marked point.
The tangent avoidance statement is over the same ground field. -/
theorem marked_open [IsIntegral Y]
    (s : Y ⟶ Spec (.of k)) [variety : IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim Y = 3) (v : AtVolume s dim 22)
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 13)) [IsClosedImmersion j]
    (comp : CompletePolarization s j) (a : Fin 14) [Nonempty (subschemeChart j a)] :
    letI := chartAlgebra j a
    ∃ (F : Fin 45 → polyGrading k 13 2) (u : chart j a),
      LinearIndependent k F ∧ (∀ i, PanelG.RegularCut.equationIdeal (F i) ≤ j.ker) ∧ u ≠ 0 ∧
      ∀ ρ : chart j a →ₐ[k] k, ρ u ≠ 0 →
        let x := fun t => ρ (PointProjAtlas.coordRatio j a t)
        (∀ b : Fin 14 → k, b a = 0 → (∀ i, aeval b (F i).val = 0) →
          (∀ i, directional x b (F i).val = 0) → b = 0) ∧
        ∃ p : Spec (.of k) ⟶ Y, p ≫ s = 𝟙 _ ∧ IsClosedImmersion p ∧ p.ker ≠ ⊥ ∧
          (⊤ ≤ p ⁻¹ᵁ subschemeChart j a) ∧ p.ker.ideal (affineChart j a) = RingHom.ker ρ.toRingHom ∧
          ∃ M : (blowUp p.ker).Modules, Stacks.Ample.IsInvertibleModule _ M ∧
            Nonempty (M ⊗ divisorSheaf ((exceptionalIdeal p.ker)^2) ≅
              (Scheme.Modules.pullback (blowUpToBase p.ker)).obj (sheafDual (canonicalBundle s))) ∧
            GeneratesStalks (id : Γ(M, ⊤) → Γ(M, ⊤)) := by
  letI := chartAlgebra j a
  obtain ⟨F,u,ind,each,nz,away⟩ := direction_open.{u,u} (n := 7) s dim v j comp a
  refine ⟨F,u,ind,each,nz,?_⟩
  intro ρ hρ x
  refine ⟨away k ρ hρ,?_⟩
  obtain ⟨p,inside,overSpec,acts⟩ := realize_chart j a ρ
  have overk : p ≫ s = 𝟙 _ := (congrArg (fun f => p ≫ f) comp.1).symm.trans overSpec
  have coord (t) : (p.appLE (subschemeChart j a) ⊤ inside ≫ (Scheme.ΓSpecIso (.of k)).hom).hom
      (PointProjAtlas.coordRatio j a t) = x t := DFunLike.congr_fun acts (PointProjAtlas.coordRatio j a t)
  have xa : x a = 1 := (congrArg ρ (normalized_self j a)).trans (map_one _)
  letI closed : IsClosedImmersion p := isClosedImmersion_of_comp_eq_id s p overk
  have ideal : p.ker.ideal (affineChart j a) = RingHom.ker ρ.toRingHom := by
    rw [Scheme.Hom.ker_apply,← acts]
    ext t
    exact (evaluate_zero_iff p _ inside t).symm
  have avoid : ∀ (K : Type u) [Field K] [Algebra k K] (b : Fin 14 → K), b a = 0 →
      (∀ i, aeval b (F i).val = 0) →
      (∀ i, directional (fun t => algebraMap k K (x t)) b (F i).val = 0) → b = 0 := by
    intro K _ _ b pivot eqs tangent
    let τ : chart j a →ₐ[k] K := (Algebra.ofId k K).comp ρ
    have nz' : τ u ≠ 0 := fun h => hρ ((map_eq_zero_iff (algebraMap k K) (algebraMap k K).injective).mp h)
    exact away K τ nz' b pivot eqs tangent
  have nz := point_ker_nonzero p dim
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  letI : IsIntegral (blowUp p.ker) := isIntegral_blowUp p.ker nz
  let f := blowUpToBase p.ker
  let E := exceptionalIdeal p.ker
  letI cart : IsEffectiveCartierDivisor (p.ker.comap f) :=
    Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal p.ker
  letI : IsEffectiveCartierDivisor (E^2) := Stacks.Divisors.isEffectiveCartierDivisor_pow cart 2
  have rep := point_presents a x j p overSpec inside coord
  have eq := polar_base_ideal j p a x xa rep F each avoid f
  exact ⟨p,overk,closed,nz,inside,ideal,hyperplane_residual j (sheafDual (canonicalBundle s))
    comp.2.1.some f (E^2) (fun i => polarForm x (F i)) eq⟩


set_option maxHeartbeats 750000 in
/-- Existence of the generated residual system suffices for the two
multiplicity bounds. No birationality of its map is used. -/
theorem marked_bounds (s : Y ⟶ Spec (.of k)) [variety : IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim Y = 3) (v : AtVolume s dim 22)
    (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p] (hp : p ≫ s = 𝟙 _) (nz : p.ker ≠ ⊥)
    (M : (blowUp p.ker).Modules) [hM : Stacks.Ample.IsInvertibleModule _ M]
    (e : M ⊗ divisorSheaf ((exceptionalIdeal p.ker)^2) ≅
      (Scheme.Modules.pullback (blowUpToBase p.ker)).obj (sheafDual (canonicalBundle s)))
    (gen : GeneratesStalks (id : Γ(M, ⊤) → Γ(M, ⊤))) :
    letI := PanelG.threefoldAnticanonicalInvertible s dim
    let a := pointLineClass (sheafDual (canonicalBundle s))
    let q := blowUpToBase p.ker ≫ s
    sections q (markedClass p a 1 4) ≤ 0 ∧ sections q (markedClass p a 1 3) = 4 ∧
    sections q (markedClass p a 1 2) = 10 := by
  letI : IsIntegral Y := variety.toIsVariety.toIsIntegral
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  obtain ⟨proj,sm,⟨c⟩⟩ := point_anticanonical s dim p M e
  letI := proj
  letI := sm
  have dx := (Section.blowup_dimension s p.ker nz).trans dim
  let q := blowUpToBase p.ker ≫ s
  letI : IsProper q := isProper_of_isProjectiveMorphism q proj.isProjective
  letI := PanelG.threefoldAnticanonicalInvertible q dx
  obtain ⟨_,four,three,two,_⟩ := tangent_system s dim v p hp nz dx
    (whiskerRightIso c.symm _ ≪≫ e) (generated_congr c gen)
  exact ⟨four,three,two⟩

end FanoThreefolds.PanelE.GenusTwelveRecognition

end MarkedPoint

section ChartOrder

open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf picardClass)
open Stacks.Picard (schemePullbackClassHom schemePullbackClass_comp)
open Stacks.ProjectiveFromSections (GeneratesStalks exists_mem_nvCover_of_generatesStalks)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open MMP.Threefold.Bridges (twistOne)

universe u
namespace FanoThreefolds.PanelE.GenusTwelveRecognition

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

end FanoThreefolds.PanelE.GenusTwelveRecognition

end ChartOrder

section PrimeDivision

open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.Ample (nonvanishingLocus)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open FanoThreefolds.PanelG.RegularCut (cutTwist equationIdeal)
open FanoThreefolds.PanelB.LinearSection (One)

universe u v w
namespace FanoThreefolds.PanelE.GenusTwelveRecognition
open GenusBound GenusBound.Point GenusBound.Products LowGenus
open GenusTenRecognition.Leading (mix)
open Stacks.ProjectiveFromSections (nvOpen)
namespace Reading

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
attribute [local instance] recognitionDivisorInvertible
attribute [local instance] PanelG.RegularCut.cutBaseInvertible PanelG.RegularCut.cutTwistInvertible
@[instance_reducible] noncomputable local instance memberDivisionTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Y : Scheme.{u}} {m : ℕ}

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

/-- Compare two products after restricting to an integral divisor. The
second factor of the left side vanishes there and the other one does not. -/
private theorem factor_on_divisor [IsIntegral Y] (i : Y ⟶ X)
    (M H : X.Modules) [Stacks.Ample.IsInvertibleModule X M] [Stacks.Ample.IsInvertibleModule X H]
    (a b : Γ(M,⊤)) (s t : Γ(H,⊤)) (hs : pullbackSectionTop i H s = 0)
    (ht : pullbackSectionTop i H t ≠ 0) (eq : mix M H a s = mix M H b t) :
    pullbackSectionTop i M b = 0 := by
  let L := (Scheme.Modules.pullback i).obj M
  let N := (Scheme.Modules.pullback i).obj H
  letI : Stacks.Ample.IsInvertibleModule Y L := isInvertible_pullbackObj i M
  letI : Stacks.Ample.IsInvertibleModule Y N := isInvertible_pullbackObj i H
  let x := pullbackSectionTop i M a
  let y := pullbackSectionTop i M b
  let z := pullbackSectionTop i H s
  let w := pullbackSectionTop i H t
  have e : mix L N x z = mix L N y w := by
    refine (pull_tensor i M H a s).symm.trans ?_
    rw [eq]
    exact pull_tensor i M H b t
  have hit : nvOpen L x ⊓ nvOpen N z = nvOpen L y ⊓ nvOpen N w :=
    (Stacks.SectionProduct.nvOpen_tensorSectionsAt L N x z).symm.trans
      ((congrArg (nvOpen (Scheme.Modules.tensorObj L N)) e).trans
        (Stacks.SectionProduct.nvOpen_tensorSectionsAt L N y w))
  by_contra ny
  have hη : genericPoint Y ∈ nvOpen L y ⊓ nvOpen N w :=
    ⟨Ratio.generic_nonvanishing L y ny,Ratio.generic_nonvanishing N w ht⟩
  rw [← hit] at hη
  have bad : genericPoint Y ∈ nonvanishingLocus N z := hη.2
  rw [show z = 0 from hs,Stacks.Ample.nonvanishingLocus_zero] at bad
  exact bad

set_option maxHeartbeats 700000 in
private theorem divide_products [IsAlgClosed k] [CharZero k]
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s] (dim : topologicalKrullDim X = 3)
    (H : X.Modules) [inv : Stacks.Ample.IsInvertibleModule X H]
    (anti : H ≅ sheafDual (canonicalBundle s)) (ample : Scheme.Modules.IsAmple X H)
    (gen : Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H inv)))
    (z t : globalSectionsOverField k s H) (nz : z ≠ 0) (nt : t ∉ Submodule.span k {z}) :
    (∀ a b : globalSectionsOverField k s H,
      productMap s H a z = productMap s H b t → b ∈ Submodule.span k {z}) ∧
    (∀ a b : globalSectionsOverField k s (H ⊗ H),
      mix (H ⊗ H) H a z = mix (H ⊗ H) H b t → ∃ l, productMap s H l z = b) := by
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  let p := Stacks.SheafOfModules.sectionsOfTop H z
  have val : p.eval (op ⊤) = z := Stacks.SheafOfModules.sectionsOfTop_eval_top H z
  have np := val.trans_ne nz
  let D := zeroScheme X H (p.eval (op ⊤))
  let i := D.subschemeι
  letI : IsIntegral D.subscheme := primitiveAmpleMember_isIntegral s dim H ample gen p np
  let R := recognitionRestriction s H i
  have ker : LinearMap.ker R = Submodule.span k {z} := by
    rw [← show (show globalSectionsOverField k s H from p.eval (op ⊤)) = z from val]
    exact (anticanonicalMemberKernel s dim H anti ample p np).2
  have rz : R z = 0 := LinearMap.mem_ker.mp (ker.ge (Submodule.subset_span rfl))
  have rt : R t ≠ 0 := fun h => nt (ker.le (LinearMap.mem_ker.mpr h))
  constructor
  · intro a b h
    rw [productMap_apply,productMap_apply] at h
    exact ker.le (LinearMap.mem_ker.mpr (factor_on_divisor i H H a b z t rz rt h))
  intro a b h
  let N : X.Modules := Scheme.Modules.tensorObj H H
  letI : Stacks.Ample.IsInvertibleModule X N :=
    inferInstanceAs (Stacks.Ample.IsInvertibleModule X (Scheme.Modules.tensorObj H H))
  have raw := factor_on_divisor i N H a b z t rz rt h
  obtain ⟨_, seq⟩ := shortExact_zeroScheme_twist_of_isRegularSection X H p
    (isRegularSection_of_eval_top_ne_zero H p np) H
  have unit : ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app (H ⊗ H)).app ⊤ b = 0 := raw
  obtain ⟨l, hl⟩ := Stacks.Algebraization.exists_app_eq_of_shortExact _ seq ⊤ b unit
  refine ⟨l, ?_⟩
  rw [productMap_apply]
  exact (congrArg (PanelB.polarizationProduct H l) val.symm).trans
    ((PanelB.polarizationProduct_section_arrow H p l).symm.trans hl)

private theorem span_preserved {R : Type*} [CommRing R] [Algebra k R]
    {V : Type*} [AddCommGroup V] [Module k V] (A : V →ₗ[k] R) {z t : V}
    (h : t ∈ Submodule.span k {z}) : A t ∈ Submodule.span k {A z} := by
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp h
  exact Submodule.mem_span_singleton.mpr ⟨a,(map_smul A a z).symm⟩

set_option maxHeartbeats 750000 in
/-- Divisibility in the first two degrees in the affine reading of H. -/
theorem primitive_values [IsAlgClosed k] [CharZero k] {R : Type u} [CommRing R] [Algebra k R]
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s] (dim : topologicalKrullDim X = 3)
    (H : X.Modules) [inv : Stacks.Ample.IsInvertibleModule X H]
    (anti : H ≅ sheafDual (canonicalBundle s)) (ample : Scheme.Modules.IsAmple X H)
    (gen : Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H inv)))
    (A : globalSectionsOverField k s H →ₗ[k] R)
    (B : globalSectionsOverField k s (H ⊗ H) →ₗ[k] R)
    (C : globalSectionsOverField k s ((H ⊗ H) ⊗ H) →ₗ[k] R)
    (ib : Function.Injective B) (ic : Function.Injective C)
    (prod : ∀ x y, B (productMap s H x y) = A x * A y)
    (mixprod : ∀ x y, C (mix (H ⊗ H) H x y) = B x * A y) :
    Primitive (LinearMap.range A) := by
  have inc := subspace_product A B (fun x y => ⟨productMap s H x y,prod x y⟩)
  constructor
  · rintro _ _ _ _ ⟨z,rfl⟩ ⟨t,rfl⟩ nz nt ⟨a,rfl⟩ ⟨b,rfl⟩ h
    apply span_preserved A
    have nd : z ≠ 0 := fun hz => nz ((congrArg A hz).trans (map_zero A))
    apply (divide_products s dim H anti ample gen z t nd (fun ht => nt (span_preserved A ht))).1 a b
    apply ib
    rw [prod,prod,mul_comm (A a),mul_comm (A b)]
    exact h
  rintro _ _ a b ⟨z,rfl⟩ ⟨t,rfl⟩ nz nt ha hb h
  obtain ⟨x,rfl⟩ := inc ha
  obtain ⟨y,rfl⟩ := inc hb
  have nd : z ≠ 0 := fun hz => nz ((congrArg A hz).trans (map_zero A))
  have e : mix (H ⊗ H) H x z = mix (H ⊗ H) H y t := by
    apply ic
    rw [mixprod,mixprod,mul_comm (B x),mul_comm (B y)]
    exact h
  obtain ⟨l,hl⟩ := (divide_products s dim H anti ample gen z t nd
    (fun ht => nt (span_preserved A ht))).2 x y e
  exact ⟨A l,LinearMap.mem_range_self A l,
    (congrArg B hl.symm).trans ((prod l z).trans (mul_comm _ _))⟩

open GenusBound.GenericLine Stacks.ProjectiveChart

set_option maxHeartbeats 850000 in
/-- Primitivity gives division in the actual chart algebra and its
subspace of normalized linear forms. -/
theorem chart_primitive [IsAlgClosed k] [CharZero k] [IsIntegral X]
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s] (dim : topologicalKrullDim X = 3)
    (v : AtVolume s dim 22) (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 13))
    [IsClosedImmersion j] (comp : CompletePolarization s j)
    (a : Fin 14) [Nonempty (subschemeChart j a)] :
    letI := chartAlgebra j a
    ∃ L : One k 13 →ₗ[k] chart j a, Function.Injective L ∧
      (∀ x, L x = normalized j a x.val) ∧ Primitive (LinearMap.range L) := by
  obtain ⟨tri,⟨pol⟩,full⟩ := comp
  subst s
  letI := chartAlgebra j a
  let q := j ≫ projToSpecCoeff k 13
  let H := cutTwist j 1
  let B := sheafDual (canonicalBundle q)
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  letI aInv : Stacks.Ample.IsInvertibleModule X B := PanelG.threefoldAnticanonicalInvertible q dim
  letI hInv : Stacks.Ample.IsInvertibleModule X H := PanelG.RegularCut.cutTwistInvertible j 1
  obtain ⟨amp,rho,index,_⟩ := v
  have aH : Scheme.Modules.IsAmple X H := Scheme.Modules.isAmple_of_iso pol.symm amp
  have cls : X.picardClass H hInv = X.picardClass B aInv :=
    (X.picardClass_eq_iff _ _ _ _).mpr ⟨pol⟩
  have gen : Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H hInv)) := by
    rw [cls]
    exact indexOneAnticanonicalGenerator q dim amp rho index
  obtain ⟨A,P,C,ia,ib,ic,prod,triple,ev⟩ := cubic_values j a
  have prim := primitive_values q dim H pol aH gen A P C ib ic prod triple
  let R : One k 13 →ₗ[k] globalSectionsOverField k q H := restrictForms j 1
  have bij : Function.Bijective R :=
    full.comp (Stacks.ProjectiveSpace.Cohomology.bijective_degreeSection (A:=k) 13 1)
  refine ⟨A.comp R,ia.comp bij.1,ev,?_⟩
  have eq : LinearMap.range (A.comp R) = LinearMap.range A := by
    ext x
    exact ⟨fun ⟨y,h⟩ => ⟨R y,h⟩, fun ⟨y,h⟩ => by
      obtain ⟨z,rfl⟩ := bij.2 y
      exact ⟨z,h⟩⟩
  rw [eq]
  exact prim

end Reading
end FanoThreefolds.PanelE.GenusTwelveRecognition

end PrimeDivision

section ChartFrame

open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf picardClass)
open Stacks.Picard (schemePullbackClassHom schemePullbackClass_comp)
open Stacks.ProjectiveFromSections (GeneratesStalks exists_mem_nvCover_of_generatesStalks)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open MMP.Threefold.Bridges (twistOne)

universe u
namespace FanoThreefolds.PanelE.GenusTwelveRecognition

open GenusBound GenusBound.Flag GenusBound.Point LowGenus
attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] PanelG.RegularCut.cutBaseInvertible PanelG.RegularCut.cutTwistInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
@[instance_reducible] noncomputable local instance chartFrameTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y : Scheme.{u}} {n : ℕ}


open GenusBound.GenericLine GenusBound.Projection MvPolynomial Stacks.ProjectiveChart
open PanelB.LinearSection (One)

private theorem chart_smooth (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 13))
    [IsClosedImmersion j] [Smooth (j ≫ projToSpecCoeff k 13)] (a : Fin 14) :
    letI := chartAlgebra j a
    Algebra.Smooth k (chart j a) := by
  letI := chartAlgebra j a
  let s := j ≫ projToSpecCoeff k 13
  let γ := (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv
  let ψ := (s.appLE ⊤ (subschemeChart j a) le_top).hom
  have hψ : RingHom.Smooth ψ :=
    s.smooth_appLE (isAffineOpen_top _) (isAffineOpen_subschemeChart j a) le_top
  rw [← RingHom.smooth_algebraMap]
  exact RingHom.Smooth.respectsIso.2 ψ γ hψ

private theorem ambient_linear_rank (k : Type u) [Field k] : Module.finrank k (One k 13) = 14 := by
  change Module.finrank k (homogeneousSubmodule (Fin 14) k 1) = _
  rw [finrank_homogeneousSubmodule,Fintype.card_fin]
  decide

private theorem square_bound {R : Type u} [CommRing R] [Algebra k R]
    (w : Fin 14 → R) (L : One k 13 →ₗ[k] R) (acts : ∀ x, L x = aeval w x.val)
    (F : Fin 45 → polyGrading k 13 2) (ind : LinearIndependent k F)
    (van : ∀ i, aeval w (F i).val = 0) :
    Module.finrank k (LinearMap.range L * LinearMap.range L) ≤ 60 := by
  let A := (aeval (R := k) w).toLinearMap.comp (polyGrading k 13 2).subtype
  have sub : LinearMap.range L * LinearMap.range L ≤ LinearMap.range A := by
    apply subspace_product
    intro x y
    exact ⟨⟨x.val*y.val,IsHomogeneous.mul x.property y.property⟩,by
      change aeval w (x.val * y.val) = _
      rw [map_mul,acts,acts]⟩
  have incl : Submodule.span k (Set.range F) ≤ LinearMap.ker A := by
    rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact van i
  have low := Submodule.finrank_mono incl
  rw [finrank_span_eq_card ind,Fintype.card_fin] at low
  have dim : Module.finrank k (polyGrading k 13 2) = 105 := by
    change Module.finrank k (homogeneousSubmodule (Fin 14) k 2) = _
    rw [finrank_homogeneousSubmodule,Fintype.card_fin]
    decide
  have eq := A.finrank_range_add_finrank_ker
  refine (Submodule.finrank_mono sub).trans ?_
  omega

private theorem mark_orders [IsIntegral Y] (s : Y ⟶ Spec (.of k))
    [variety : IsProjectiveVariety k s] [Smooth s] (dim : topologicalKrullDim Y = 3)
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 13)) [IsClosedImmersion j]
    (comp : CompletePolarization s j) (a : Fin 14)
    (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p] (nz : p.ker ≠ ⊥)
    (inside : ⊤ ≤ p ⁻¹ᵁ subschemeChart j a) :
    letI := chartAlgebra j a
    letI := PanelG.threefoldAnticanonicalInvertible s dim
    let h := pointLineClass (sheafDual (canonicalBundle s))
    let q := blowUpToBase p.ker ≫ s
    ∀ (L : One k 13 →ₗ[k] chart j a), Function.Injective L →
      (∀ x, L x = normalized j a x.val) → ∀ (ρ : chart j a →ₐ[k] k),
      p.ker.ideal (affineChart j a) = RingHom.ker ρ.toRingHom →
      ∀ r d : ℕ, sections q (markedClass p h 1 r) ≤ (d : ℤ) →
      Module.finrank k (orderSpace (LinearMap.range L) ρ r) ≤ d := by
  letI := chartAlgebra j a
  refine fun L inj acts ρ eq r d bound => ?_
  obtain ⟨A,_,inc,lift,rank⟩ := chart_order s dim j comp a p nz inside r L inj acts
  rw [eq] at lift
  exact order_bound _ ρ r d A inc lift (rank.le.trans bound)

set_option maxHeartbeats 750000 in
/-- Choose a mark with tangent avoidance and the required orders on the complete system. -/
theorem marked_chart_with_center [IsIntegral Y] (s : Y ⟶ Spec (.of k))
    [variety : IsProjectiveVariety k s] [Smooth s] (dim : topologicalKrullDim Y = 3)
    (v : AtVolume s dim 22)
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 13)) [IsClosedImmersion j]
    (comp : CompletePolarization s j) (a : Fin 14) [Nonempty (subschemeChart j a)] :
    letI := chartAlgebra j a
    ∃ (L : One k 13 →ₗ[k] chart j a) (ρ : chart j a →ₐ[k] k),
      Function.Injective L ∧ (∀ x, L x = normalized j a x.val) ∧
      Orders (LinearMap.range L) ρ ∧ Nonempty (Frame ρ) ∧
      (∃ p : Spec (.of k) ⟶ Y, p ≫ s = 𝟙 _ ∧ IsClosedImmersion p ∧ p.ker ≠ ⊥ ∧
        (⊤ ≤ p ⁻¹ᵁ subschemeChart j a) ∧ p.ker.ideal (affineChart j a) = RingHom.ker ρ.toRingHom ∧
        ∃ M : (blowUp p.ker).Modules, Stacks.Ample.IsInvertibleModule _ M ∧
          Nonempty (M ⊗ divisorSheaf ((exceptionalIdeal p.ker)^2) ≅
            (Scheme.Modules.pullback (blowUpToBase p.ker)).obj (sheafDual (canonicalBundle s))) ∧
          GeneratesStalks (id : Γ(M, ⊤) → Γ(M, ⊤))) ∧
      ∃ F : Fin 45 → polyGrading k 13 2,
        (∀ i, aeval (PointProjAtlas.coordRatio j a) (F i).val = 0) ∧
        ∀ b : Fin 14 → k, b a = 0 → (∀ i, aeval b (F i).val = 0) →
          (∀ i, directional (fun t => ρ (PointProjAtlas.coordRatio j a t)) b (F i).val = 0) → b = 0 := by
  letI := chartAlgebra j a
  letI : Algebra.FiniteType k (chart j a) := chart_finite j a
  letI : Smooth (j ≫ projToSpecCoeff k 13) := comp.1.symm ▸ inferInstanceAs (Smooth s)
  letI : Algebra.Smooth k (chart j a) := chart_smooth j a
  obtain ⟨L,inj,acts,prim⟩ := Reading.chart_primitive s dim v j comp a
  obtain ⟨F,u,ind,each,nu,away⟩ := marked_open s dim v j comp a
  obtain ⟨ρ,hρ⟩ := rational_away k u nu
  obtain ⟨tangent,p,hp,cl,nz,inside,ideal,M,inv,⟨e⟩,gen⟩ := away ρ hρ
  obtain ⟨four,three,two⟩ := marked_bounds s dim v p hp nz M e gen
  have jets := GenusBound.Conic.smooth_mark_rank (m := 3) s dim (subschemeChart j a)
    (isAffineOpen_subschemeChart j a) ρ
  have bounds := mark_orders s dim j comp a p nz inside L inj acts ρ ideal
  have vanish (i : Fin 45) : aeval (PointProjAtlas.coordRatio j a) (F i).val = 0 := by
    rw [evaluate_ratios]
    have mem := mem_imagePrime_of_equation j 2 (F i) (each i) (genericPoint Y)
    exact (normalized_zero_iff j a 2 (F i)).mpr mem
  let X₀ : One k 13 := ⟨MvPolynomial.X a,isHomogeneous_X k a⟩
  have one : 1 ∈ LinearMap.range L :=
    ⟨X₀,(acts X₀).trans (normalized_self j a)⟩
  refine ⟨L,ρ,inj,acts,⟨(LinearMap.finrank_range_of_inj inj).trans (ambient_linear_rank k),
    one,square_bound (PointProjAtlas.coordRatio j a) L (fun x => (acts x).trans
      (evaluate_ratios j a x.val).symm) F ind vanish,jets,bounds 2 10 two.le,
    bounds 3 4 three.le,bounds 4 0 four,prim⟩,
    exists_frame ρ jets,⟨p,hp,cl,nz,inside,ideal,M,inv,⟨e⟩,gen⟩,F,vanish,tangent⟩

/-- Choose a mark with tangent avoidance and the required orders on the complete system. -/
theorem marked_chart [IsIntegral Y] (s : Y ⟶ Spec (.of k))
    [variety : IsProjectiveVariety k s] [Smooth s] (dim : topologicalKrullDim Y = 3)
    (v : AtVolume s dim 22)
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 13)) [IsClosedImmersion j]
    (comp : CompletePolarization s j) (a : Fin 14) [Nonempty (subschemeChart j a)] :
    letI := chartAlgebra j a
    ∃ (L : One k 13 →ₗ[k] chart j a) (ρ : chart j a →ₐ[k] k),
      Function.Injective L ∧ (∀ x, L x = normalized j a x.val) ∧
      Orders (LinearMap.range L) ρ ∧ Nonempty (Frame ρ) ∧
      ∃ F : Fin 45 → polyGrading k 13 2,
        (∀ i, aeval (PointProjAtlas.coordRatio j a) (F i).val = 0) ∧
        ∀ b : Fin 14 → k, b a = 0 → (∀ i, aeval b (F i).val = 0) →
          (∀ i, directional (fun t => ρ (PointProjAtlas.coordRatio j a t)) b (F i).val = 0) → b = 0 := by
  letI := chartAlgebra j a
  obtain ⟨L,ρ,i,h,o,f,_,sys⟩ := marked_chart_with_center s dim v j comp a
  exact ⟨L,ρ,i,h,o,f,sys⟩

/-- The order filtration of the actual complete system at a mark
on a nonempty standard chart. The cubic subspace has four independent
members, and its products with all quadrics have dimension at most fifteen. -/
theorem marked_leading [IsIntegral Y] (s : Y ⟶ Spec (.of k))
    [IsProjectiveVariety k s] [Smooth s] (dim : topologicalKrullDim Y = 3)
    (v : AtVolume s dim 22)
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 13)) [IsClosedImmersion j]
    (comp : CompletePolarization s j) (a : Fin 14) [Nonempty (subschemeChart j a)] :
    letI := chartAlgebra j a
    ∃ (L : One k 13 →ₗ[k] chart j a) (ρ : chart j a →ₐ[k] k) (f : Frame ρ),
      Function.Injective L ∧ (∀ x, L x = normalized j a x.val) ∧
      Orders (LinearMap.range L) ρ ∧
      f.leading (LinearMap.range L) 2 = Forms k 2 ∧
      Module.finrank k (f.leading (LinearMap.range L) 3) = 4 ∧
      Module.finrank k (Forms k 2 * f.leading (LinearMap.range L) 3 :
        Submodule k (PlaneRing k)) ≤ 15 := by
  letI := chartAlgebra j a
  obtain ⟨L,ρ,inj,h,o,⟨f⟩,_⟩ := marked_chart s dim v j comp a
  exact ⟨L,ρ,f,inj,h,o,f.leading_second o,f.leading_third_rank o,f.quintic_bound o⟩

end FanoThreefolds.PanelE.GenusTwelveRecognition

end ChartFrame
