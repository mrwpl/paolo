import FanoThreefolds.PanelEGenusTwoSexticModel
import FanoThreefolds.PanelEGenusTwoSexticTarget
import FanoThreefolds.DoubleCoverAlgebraIdentification
import FanoThreefolds.DoubleSolidConstructionBranch
import FanoThreefolds.PanelEGenusTwoCoverAlgebraProof

section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff polyGrading)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra
namespace FanoThreefolds.PanelE

attribute [local instance] sexticLineInvertible

private theorem quadraticChart_composite {Y P S : Scheme.{u}}
    (i : Y ⟶ P) (p : P ⟶ S) (U : P.Opens) :
    (i.app U).hom.comp (p.appLE ⊤ U (by simp)).hom =
      ((i ≫ p).appLE ⊤ (i ⁻¹ᵁ U) (by simp)).hom := by
  let c := p.appLE ⊤ U (by simp)
  apply congrArg (fun m : Γ(S,⊤) ⟶ Γ(Y,i ⁻¹ᵁ U) => m.hom)
  exact (congrArg (fun g => c ≫ g) (i.app_eq_appLE (U := U))).trans
    (Scheme.Hom.appLE_comp_appLE i p ⊤ U (i ⁻¹ᵁ U) (by simp) le_rfl)

/-- Killing the odd root in each quadratic chart preserves formal smoothness over the field. -/
theorem quadraticBranch_smooth_of_coverSmooth {k : Type u} [Field k]
    (N : (DoubleSolidBase k).Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible (DoubleSolidBase k).sheaf.obj
      (DoubleSolidBase k).ringCatSheaf.property N]
    (σ : (MMP.Mori.cyclicCoverSituation N).symmetricAlgebra.piece (2 : ℤ) ⟶
      doubleCoverStructure (DoubleSolidBase k))
    (D : (DoubleSolidBase k).IdealSheafData) (eqD : MMP.Mori.zeroSchemeIdeal N 2 σ = D)
    (hs : Smooth (MMP.Mori.cyclicCoverToBase N 2 σ ≫ projToSpecCoeff k 3)) :
    Smooth (D.subschemeι ≫ projToSpecCoeff k 3) := by
  let i := D.subschemeι
  let π := MMP.Mori.cyclicCoverToBase N 2 σ
  let p := projToSpecCoeff k 3
  letI : Smooth (π ≫ p) := hs
  letI : IsAffineHom π := MMP.Mori.isAffineHom_cyclicCoverToBase N 2 σ
  letI : Smooth p := Stacks.AlgebraicGeometry.ProjPolyChart.smooth_projToSpecCoeff k 3
  letI : LocallyOfFinitePresentation (i ≫ p) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have locally (z : D.subscheme) : ∃ V : D.subscheme.affineOpens, z ∈ V.1 ∧
      ((i ≫ p).appLE ⊤ V.1 le_top).hom.Smooth := by
    obtain ⟨U,hz,a,φ,hφ,hφC,hker,hbranch⟩ := MMP.Mori.exists_cyclicCover_chart N 2 σ (i z)
    refine ⟨⟨i ⁻¹ᵁ U.1, U.2.preimage i⟩, hz, RingHom.smooth_def.2 ⟨?_, ?_⟩⟩
    · have ideal : D.ideal U = Ideal.span {a} := (doubleSolid_affineIdealEq eqD.symm U).trans hbranch
      have cov := (π ≫ p).smooth_appLE (isAffineOpen_top _) (U.2.preimage π) le_top
      rw [← quadraticChart_composite i p U.1]
      apply doubleSolid_formallySmooth_branch_chart (p.appLE ⊤ U.1 le_top).hom φ
        (i.app U.1).hom a hφ (D.subschemeι_app_surjective U) hker ((D.ker_subschemeι_app U).trans ideal)
      rw [hφC, quadraticChart_composite π p U.1]
      exact (RingHom.smooth_def.1 cov).1
    · exact (i ≫ p).finitePresentation_appLE (isAffineOpen_top _) (U.2.preimage i) le_top
  choose V mem smoothV using locally
  exact HasRingHomProperty.of_iSup_eq_top (Q := RingHom.Smooth) V
    (eq_top_iff.mpr fun z _ => Opens.mem_iSup.mpr ⟨z, mem z⟩) smoothV

theorem sexticBranchSmooth_of_nativeCoverSmooth {k : Type u} [Field k] (F : polyGrading k 3 6)
    (nz : F.val ≠ 0) (hs : Smooth (sexticDoubleProjection F ≫ projToSpecCoeff k 3)) :
    IsSmoothSexticBranch F :=
  quadraticBranch_smooth_of_coverSmooth (sexticLine k) (sexticPairing F) (sexticIdeal F)
    (sexticBranchIdealAgreement F nz) hs

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (degreeSection)
open Stacks.AlgebraicGeometry.ReflexiveModules

universe u
attribute [local instance] MvPolynomial.gradedAlgebra
namespace FanoThreefolds.PanelE

attribute [local instance] sexticLineInvertible

/-- The square of an odd module morphism is the degree-two part of the induced graded algebra map. -/
theorem quadraticOdd_squareEvaluation {Y S : Scheme.{u}} (π : Y ⟶ S)
    (N : S.Modules) [AlgebraicGeometry.SheafOfModules.IsInvertible S.sheaf.obj S.ringCatSheaf.property N]
    (i : N ⟶ (Scheme.Modules.pushforward π).obj (doubleCoverStructure Y)) :
    let D := MMP.Mori.cyclicCoverSituation N
    ∃ q : D.symmetricAlgebra.piece (2 : ℤ) ⟶ (Scheme.Modules.pushforward π).obj (doubleCoverStructure Y),
      ∀ (U : S.Opens) (x y : Γ(N,U)),
        let e := (D.symmetricPieceIsoTensorPower 1).inv.val.app (op U)
        (q.val.app (op U) ((D.symmetricAlgebra.mul 1 1).app (op U) (e x) (e y)) : Γ(Y,π ⁻¹ᵁ U)) =
          doubleCoverSectionFunction π i U x * doubleCoverSectionFunction π i U y := by
  let D := MMP.Mori.cyclicCoverSituation N
  let R := Stacks.AffineAlgebraEquivalence.pushforwardAlgebra π
  let e := D.symmetricPieceIsoTensorPower 1
  let E := Stacks.RelativeSpec.unitalHomEquivModuleHom D.symmetricAlgebra R D.symmetricAlgebraGen
    D.isSymmetricAlgebra_symmetricAlgebra
  let ψ := E.symm (D.symmetricAlgebraGen ≫ e.hom ≫ i)
  have hext : D.symmetricAlgebraGen ≫ ψ.app 1 = D.symmetricAlgebraGen ≫ e.hom ≫ i :=
    E.apply_symm_apply _
  refine ⟨ψ.app 2, ?_⟩
  intro U x y
  have hx (z : Γ(N,U)) : (ψ.app 1).val.app (op U) (e.inv.val.app (op U) z) =
      doubleCoverSectionFunction π i U z := by
    let b := e.inv.val.app (op U) z
    let c := D.symmetricAlgebraGenIso.inv.val.app (op U) b
    have hgen : D.symmetricAlgebraGen.val.app (op U) c = b := by
      rw [D.symmetricAlgebraGen_eq]
      exact congrArg (fun h => h.val.app (op U) b) D.symmetricAlgebraGenIso.inv_hom_id
    have hval : e.hom.val.app (op U) b = z :=
      congrArg (fun h => h.val.app (op U) z) e.inv_hom_id
    have hcoordinate := congrArg
      (fun f : D.L ⟶ (Scheme.Modules.pushforward π).obj (doubleCoverStructure Y) =>
        (f.val.app (op U) c : Γ(Y,π ⁻¹ᵁ U))) hext
    exact (congrArg ((ψ.app 1).val.app (op U)) hgen.symm).trans
      (hcoordinate.trans (congrArg (doubleCoverSectionFunction π i U)
        ((congrArg (e.hom.val.app (op U)) hgen).trans hval)))
  exact (ψ.map_mul 1 1 (op U) (e.inv.val.app (op U) x) (e.inv.val.app (op U) y)).trans
    (congrArg₂ (fun a b : Γ(Y,π ⁻¹ᵁ U) => a * b) (hx x) (hx y))

/-- Every functional on the symmetric square of O(-3) comes from an ordinary homogeneous sextic. -/
theorem sexticPairing_surjective (k : Type u) [Field k] :
    Function.Surjective (@sexticPairing k _) := by
  intro σ
  let T := doubleSolidTwist k 6
  let P := DoubleSolidBase k
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible P.sheaf.obj P.ringCatSheaf.property T :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).1 (doubleSolidTwistInvertible k 6)
  let e := sexticSquareDualIso k
  obtain ⟨z,hz⟩ := exists_globalSection_of_dualFunctional T (e.inv ≫ σ)
  obtain ⟨F,hF⟩ := (Stacks.ProjectiveSpace.Cohomology.bijective_degreeSection_mvPolynomial k 3 6).2 z
  refine ⟨F, ?_⟩
  change e.hom ≫ dualEvalHom T (degreeSection (polyGrading k 3) 6 F) = σ
  rw [hF, hz]
  exact e.hom_inv_id_assoc σ

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.AlgebraicGeometry.ReflexiveModules
open AlgebraicGeometry.ProjectiveSpectrum.Proj (degreeSection degreeSection_zero)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra
namespace FanoThreefolds.PanelE

attribute [local instance] sexticLineInvertible

private theorem evenOddCoordinates {S Y : Scheme.{u}} (π : Y ⟶ S) (N : S.Modules)
    (i : N ⟶ (Scheme.Modules.pushforward π).obj (doubleCoverStructure Y))
    (e : (Scheme.Modules.pushforward π).obj (doubleCoverStructure Y) ≅ doubleCoverStructure S ⊞ N)
    (e₀ : biprod.inl ≫ e.inv = doubleCoverUnitHom π)
    (e₁ : biprod.inr ≫ e.inv = i) (U : S.Opens) :
    Function.Bijective (fun p : Γ(S,U) × Γ(N,U) => π.app U p.1 + doubleCoverSectionFunction π i U p.2) := by
  let O := doubleCoverStructure S
  let V := op U
  let z : Γ(S,U) × Γ(N,U) ≃ (O ⊞ N).val.obj V := {
    toFun v := _root_.SheafOfModules.biprodInl O N V v.1 + _root_.SheafOfModules.biprodInr O N V v.2
    invFun t := (_root_.SheafOfModules.biprodFst O N V t, _root_.SheafOfModules.biprodSnd O N V t)
    left_inv := fun ⟨a,b⟩ => by
      apply Prod.ext
      · exact (map_add (_root_.SheafOfModules.biprodFst O N V) _ _).trans
          ((congrArg₂ (· + ·) (_root_.SheafOfModules.biprodFst_inl O N V a)
            (_root_.SheafOfModules.biprodFst_inr O N V b)).trans (add_zero a))
      · exact (map_add (_root_.SheafOfModules.biprodSnd O N V) _ _).trans
          ((congrArg₂ (· + ·) (_root_.SheafOfModules.biprodSnd_inl O N V a)
            (_root_.SheafOfModules.biprodSnd_inr O N V b)).trans (zero_add b))
    right_inv := _root_.SheafOfModules.biprodSections_total O N V }
  let ev := _root_.SheafOfModules.evaluation S.ringCatSheaf V
  have coordinates (p : Γ(S,U) × Γ(N,U)) :
      (ev.mapIso e.symm).toLinearEquiv (z p) = π.app U p.1 + doubleCoverSectionFunction π i U p.2 := by
    change e.inv.val.app V (_root_.SheafOfModules.biprodInl O N V p.1 + _root_.SheafOfModules.biprodInr O N V p.2) = _
    exact ((e.inv.val.app V).hom.map_add _ _).trans <| congrArg₂ (fun v w : Γ(Y,π ⁻¹ᵁ U) => v+w)
      (congrArg (fun f : O ⟶ (Scheme.Modules.pushforward π).obj (doubleCoverStructure Y) =>
        f.val.app V p.1) e₀)
      (congrArg (fun f : N ⟶ (Scheme.Modules.pushforward π).obj (doubleCoverStructure Y) =>
        f.val.app V p.2) e₁)
  exact (funext coordinates) ▸ (ev.mapIso e.symm).toLinearEquiv.bijective.comp z.bijective

private theorem zeroSextic_product {k : Type u} [Field k] (U : (DoubleSolidBase k).Opens)
    (x y : Γ(sexticLine k,U)) : sexticOddProduct (k := k) 0 U x y = 0 := by
  let T := doubleSolidTwist k 6
  let D := sexticSituation k
  let e := (D.symmetricPieceIsoTensorPower 1).inv.val.app (op U)
  let t := (sexticSquareDualIso k).hom.val.app (op U) ((D.symmetricAlgebra.mul 1 1).app (op U) (e x) (e y))
  let r := T.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
  change dualEvalLinearMap T t (r (degreeSection (polyGrading k 3) 6 0)) = 0
  rw [degreeSection_zero]
  exact (congrArg (dualEvalLinearMap T t) r.hom.map_zero).trans (dualEvalLinearMap T t).map_zero

/-- A zero polynomial would force every odd function to be nilpotent on a reduced source. -/
theorem sexticEquation_ne_zero {k : Type u} [Field k] {X : Scheme.{u}} [IsReduced X]
    (π : X ⟶ DoubleSolidBase k) (F : polyGrading k 3 6) (algebra : HasSexticPushforwardAlgebra π F) :
    F.val ≠ 0 := by
  intro h0
  obtain rfl : F = 0 := Subtype.ext h0
  obtain ⟨i,bij,mul⟩ := algebra
  let P := DoubleSolidBase k
  let N := sexticLine k
  letI : IsIntegral P := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 3
  let p : P := genericPoint P
  obtain ⟨V,mem,_,⟨b⟩⟩ :=
    exists_affineOpen_dualBasisOne_of_isInvertible N p (show p ∈ (⊤ : P.Opens) from trivial)
  letI : Nonempty (V.1 : P.Opens) := ⟨⟨p,mem⟩⟩
  let x := dualBasisSection N b
  let v := doubleCoverSectionFunction π i V.1
  have zero : v x = 0 := (show IsNilpotent (v x) from ⟨2,
    (pow_two _).trans ((mul V.1 x x).trans
      ((congrArg (π.app V.1).hom (zeroSextic_product V.1 x x)).trans (π.app V.1).hom.map_zero))⟩).eq_zero
  have zero' : v 0 = 0 := (i.val.app (op V.1)).hom.map_zero
  have pair : ((0 : Γ(P,V.1)), x) = (0,0) := (bij V.1).1
    (congrArg (fun a : Γ(X,π ⁻¹ᵁ V.1) => π.app V.1 0 + a) (zero.trans zero'.symm))
  have val : dualEvalLinearMap N (dualBasisCoord N b) x = (1 : Γ(P,V.1)) := evalAt_dualBasisSection b
  rw [show x = 0 from congrArg Prod.snd pair, map_zero] at val
  exact zero_ne_one val

/-- The same finite morphism and its normalized trace supply the polynomial and its multiplication. -/
theorem sexticEquation_of_coverAlgebra {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
    [IsIntegral X] (π : X ⟶ DoubleSolidBase k) [IsFinite π] [IsDominant π]
    (algebra : GenusTwoCoverAlgebraData π) :
    ∃ F : polyGrading k 3 6, F.val ≠ 0 ∧ HasSexticPushforwardAlgebra π F := by
  let P := DoubleSolidBase k
  let O := doubleCoverStructure P
  let N := sexticLine k
  letI : IsIntegral P := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 3
  letI : Smooth (projToSpecCoeff k 3) := Stacks.AlgebraicGeometry.ProjPolyChart.smooth_projToSpecCoeff k 3
  letI : IsNormal P := isNormal_of_isRegular P (isRegular_of_smooth_over_field (projToSpecCoeff k 3))
  let τ := doubleCoverTrace (projToSpecCoeff k 3) π
  obtain ⟨b,e,_,even,odd,product⟩ := algebra
  let i : N ⟶ _ := b.inv ≫ kernel.ι τ
  have kernelEq : i ≫ τ = (0 : N ⟶ O) :=
    (Category.assoc b.inv (kernel.ι τ) τ).trans <|
      (congrArg (fun f : kernel τ ⟶ O => b.inv ≫ f) (kernel.condition τ)).trans (comp_zero (f := b.inv))
  obtain ⟨q,square⟩ := quadraticOdd_squareEvaluation π N i
  obtain ⟨F,pairing⟩ := sexticPairing_surjective k (q ≫ τ)
  have intrinsic : HasSexticPushforwardAlgebra π F := by
    refine ⟨i,evenOddCoordinates π N i e even odd,?_⟩
    intro U x y
    have tr (a : Γ(N,U)) : τ.val.app (op U) (doubleCoverSectionFunction π i U a) = 0 :=
      congrArg (fun h : N ⟶ O => (h.val.app (op U) a : Γ(P,U))) kernelEq
    refine (product U _ _ (tr x) (tr y)).trans <| congrArg (π.app U).hom ?_
    unfold sexticOddProduct
    rw [pairing]
    exact congrArg (τ.val.app (op U)) (square U x y).symm
  exact ⟨F, sexticEquation_ne_zero π F intrinsic, intrinsic⟩

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open Stacks.AffineAlgebraEquivalence (pushforwardAlgebra isQuasicoherent_pushforwardAlgebra)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra
namespace FanoThreefolds.PanelE

private theorem multiplicative_of_oddProducts
    {R C D M : Type*} [CommRing R] [CommRing C] [CommRing D]
    (a : R →+* C) (b : R →+* D) (f : C →+ D) (i : M → C)
    (unitMap : ∀ r, f (a r) = b r)
    (scalarMap : ∀ r t, f (a r * t) = b r * f t)
    (span : Function.Surjective (fun v : R × M => a v.1 + i v.2))
    (oddMap : ∀ x y, f (i x * i y) = f (i x) * f (i y)) :
    ∀ z t, f (z * t) = f z * f t := by
  rintro z t
  obtain ⟨⟨r,x⟩,rfl⟩ := span z
  obtain ⟨⟨s,y⟩,rfl⟩ := span t
  simp only [add_mul, mul_add, map_add, mul_comm (i x) (a s), scalarMap, oddMap, unitMap]
  ring

private noncomputable abbrev imageUnit {S X : Scheme.{u}} (π : X ⟶ S) :=
  (Scheme.Modules.pushforward π).obj (doubleCoverStructure X)

private noncomputable def algebraIsoOfSexticProducts {k : Type u} [Field k] {X Y : Scheme.{u}}
    (π : X ⟶ DoubleSolidBase k) (p : Y ⟶ DoubleSolidBase k) (F : polyGrading k 3 6)
    (hx : HasSexticPushforwardAlgebra π F) (hy : HasSexticPushforwardAlgebra p F) :
    pushforwardAlgebra π ≅ pushforwardAlgebra p := by
  classical
  let S := DoubleSolidBase k
  let N := sexticLine k
  let i := hx.choose
  let j := hy.choose
  obtain ⟨bi,mi⟩ := hx.choose_spec
  obtain ⟨bj,mj⟩ := hy.choose_spec
  let b₁ := doubleCoverModuleIsoOfCoordinates π N i bi
  let b₂ := doubleCoverModuleIsoOfCoordinates p N j bj
  let e : imageUnit π ≅ imageUnit p := b₁ ≪≫ b₂.symm
  have evenEq : doubleCoverUnitHom π ≫ e.hom = doubleCoverUnitHom p := by
    have incl : biprod.inl ≫ b₁.inv = doubleCoverUnitHom π :=
      doubleCoverModuleIsoOfCoordinates_even π N i bi
    calc
      doubleCoverUnitHom π ≫ e.hom = (biprod.inl ≫ b₁.inv) ≫ e.hom :=
        congrArg (fun f : doubleCoverStructure S ⟶ imageUnit π => f ≫ e.hom) incl.symm
      _ = biprod.inl ≫ b₂.inv := by simp [e]
      _ = doubleCoverUnitHom p := doubleCoverModuleIsoOfCoordinates_even p N j bj
  have oddEq : i ≫ e.hom = j := by
    calc
      i ≫ e.hom = (biprod.inr ≫ b₁.inv) ≫ e.hom :=
        congrArg (fun f : N ⟶ imageUnit π => f ≫ e.hom)
          (doubleCoverModuleIsoOfCoordinates_odd π N i bi).symm
      _ = biprod.inr ≫ b₂.inv := by simp [e]
      _ = j := doubleCoverModuleIsoOfCoordinates_odd p N j bj
  let φ (U : S.Opens) : Γ(X,π ⁻¹ᵁ U) →+ Γ(Y,p ⁻¹ᵁ U) :=
    (e.hom.val.app (op U)).hom.toAddMonoidHom
  have base (U : S.Opens) (a : Γ(S,U)) : φ U (π.app U a) = p.app U a :=
    congrArg (fun f : doubleCoverStructure S ⟶ imageUnit p => f.val.app (op U) a) evenEq
  have odd (U : S.Opens) (x : Γ(N,U)) :
      φ U (doubleCoverSectionFunction π i U x) = doubleCoverSectionFunction p j U x :=
    congrArg (fun f : N ⟶ imageUnit p => f.val.app (op U) x) oddEq
  have one (U : S.Opens) : φ U 1 = 1 :=
    (congrArg (φ U) (π.app U).hom.map_one.symm).trans ((base U 1).trans (p.app U).hom.map_one)
  have mul (U : S.Opens) := multiplicative_of_oddProducts (π.app U).hom (p.app U).hom
    (φ U) (doubleCoverSectionFunction π i U) (base U)
    (fun a t => (e.hom.val.app (op U)).hom.map_smul a t) (bi U).2
    (fun x y => (congrArg (φ U) (mi U x y)).trans (((base U _).trans (mj U x y).symm).trans
      (congrArg₂ (fun v w : Γ(Y,p ⁻¹ᵁ U) => v*w) (odd U x).symm (odd U y).symm)))
  let A := pushforwardAlgebra π
  let B := pushforwardAlgebra p
  let f : A ⟶ B := Stacks.RelativeSpec.AlgebraSheaf.homOfMultiplicative
    (A := A) (B := B) e.hom (fun U => one U.unop) (fun U => mul U.unop)
  letI (U : S.Opensᵒᵖ) : IsIso (f.right.hom.app U) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (((_root_.SheafOfModules.evaluation S.ringCatSheaf U).mapIso e).toLinearEquiv.bijective)
  letI : IsIso f.right.hom := NatIso.isIso_of_isIso_app _
  exact Under.isoMk (ObjectProperty.isoMk _ (asIso f.right.hom)) (Under.w f)

/-- Matching sextic multiplication on all opens identifies the two affine schemes over the given base. -/
theorem sexticAlgebra_iso_over {k : Type u} [Field k] {X Y : Scheme.{u}}
    (π : X ⟶ DoubleSolidBase k) (p : Y ⟶ DoubleSolidBase k) [IsAffineHom π] [IsAffineHom p]
    (F : polyGrading k 3 6) (hx : HasSexticPushforwardAlgebra π F) (hy : HasSexticPushforwardAlgebra p F) :
    ∃ e : X ≅ Y, e.hom ≫ p = π := by
  let A := pushforwardAlgebra p
  letI : Stacks.RelativeSpec.AlgebraSheaf.IsQuasicoherent A := isQuasicoherent_pushforwardAlgebra p
  let ea := algebraIsoOfSexticProducts π p F hx hy
  let e := relativeSpecOverIsoOfAlgebraIso π A ea ≪≫
    (relativeSpecOverIsoOfAlgebraIso p A (Iso.refl _)).symm
  exact ⟨(Over.forget _).mapIso e, Over.w e.hom⟩

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra
namespace FanoThreefolds.PanelE

attribute [local instance] sexticLineInvertible

/-- Intrinsic genus-two recognition for the complete anticanonical system over the original field. -/
theorem genusTwoRecognitionStatement_proved : GenusTwoRecognitionStatement.{u} := by
  refine fun k _ _ _ X s _ _ dim ample rho index cube => ?_
  obtain ⟨four,gen,π,tri,pol,bij,fin,dom,flat,rank,data⟩ :=
    genusTwoCoverAlgebraStatement_proved.2 k X s dim ample rho index cube
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  letI : IsFinite π := fin
  letI : IsDominant π := dom
  obtain ⟨F,nz,alg⟩ := sexticEquation_of_coverAlgebra π data
  let p := sexticDoubleProjection F
  letI : IsAffineHom p := MMP.Mori.isAffineHom_cyclicCoverToBase (sexticLine k) 2 (sexticPairing F)
  obtain ⟨e,overBase⟩ := sexticAlgebra_iso_over π p F alg (sexticNativeAlgebra F)
  have triangle : e.hom ≫ (p ≫ projToSpecCoeff k 3) = s := by rw [← Category.assoc, overBase, tri]
  have smooth : Smooth (p ≫ projToSpecCoeff k 3) := by
    have fac : e.inv ≫ s = p ≫ projToSpecCoeff k 3 := by rw [← triangle, Iso.inv_hom_id_assoc]
    rw [← fac]
    infer_instance
  exact ⟨four,gen,π,⟨tri,pol,bij,fin,flat,rank⟩,F,nz,sexticBranchSmooth_of_nativeCoverSmooth F nz smooth,
    sexticBranchIdealAgreement F nz,alg,e,overBase⟩

end FanoThreefolds.PanelE

end
