import FanoThreefolds.DoubleSolidProposal
import StacksFrontier.AlgebraicGeometry.DeRham.LineBundle.TotalSpaceUniversal
import StacksFrontier.AlgebraicGeometry.DeRham.LineBundle.TotalSpaceGradedForms
import StacksFrontier.AlgebraicGeometry.Divisors.NormalCone.ConormalPushforward
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeIdealSheaf
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.TwistGlobalSectionsPolynomial
import FanoThreefolds.DoubleCoverAlgebraCore
import StacksFrontier.AlgebraicGeometry.Morphisms.Affine.RelativeSpecCriterion
import StacksFrontier.AlgebraicGeometry.RelativeSpec.AlgebraSheafMultiplication

section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (degreeSection)
open Stacks.AlgebraicGeometry.ReflexiveModules

universe u
namespace FanoThreefolds

/-- Every functional on the dual of an invertible sheaf evaluates a genuine global section. -/
theorem exists_globalSection_of_dualFunctional {S : Scheme.{u}} (L : S.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible S.sheaf.obj S.ringCatSheaf.property L]
    (v : dualSheaf L ⟶ _root_.SheafOfModules.unit S.ringCatSheaf) :
    ∃ z : Γ(L, ⊤), dualEvalHom L z = v := by
  let μ : Γ(dualSheaf (dualSheaf L), ⊤) := (restrFun S.sheaf.obj (⊤ : S.Opens)).map v.val
  letI : IsIso (toDoubleDual L) := isIso_toDoubleDual_of_isInvertible L
  have surj : Function.Surjective ((toDoubleDual L).app (⊤ : S.Opens)) :=
    ((ConcreteCategory.isIso_iff_bijective _).mp
      (Scheme.Modules.Hom.isIso_iff_isIso_app.mp (inferInstance : IsIso (toDoubleDual L)) ⊤)).2
  obtain ⟨z, hz⟩ := surj μ
  refine ⟨z, ?_⟩
  ext U x
  let W : Over (⊤ : S.Opens) := Over.mk (homOfLE (le_top : U ≤ ⊤))
  exact (dualEvalHom_app L z U x).trans <| (toDoubleDual_dualPairing L z W x).symm.trans
    (congrArg (fun t : Γ(dualSheaf (dualSheaf L), ⊤) => dualPairing (dualSheaf L) t W x) hz)

/-- All multiplications on the square of the odd line are evaluation at homogeneous quartics. -/
theorem doubleSolidQuarticPairing_surjective (k : Type u) [Field k] :
    Function.Surjective (@doubleSolidQuarticPairing k _) := by
  intro σ
  let T := doubleSolidTwist k 4
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible (DoubleSolidBase k).sheaf.obj
      (DoubleSolidBase k).ringCatSheaf.property T :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).1 (doubleSolidTwistInvertible k 4)
  let e := doubleSolidSquareDualIso k
  obtain ⟨z, hz⟩ := exists_globalSection_of_dualFunctional T (e.inv ≫ σ)
  obtain ⟨F, hF⟩ := (Stacks.ProjectiveSpace.Cohomology.bijective_degreeSection_mvPolynomial k 3 4).2 z
  refine ⟨F, ?_⟩
  change e.hom ≫ dualEvalHom T (degreeSection (polyGrading k 3) 4 F) = σ
  rw [hF, hz]
  exact e.hom_inv_id_assoc σ

private noncomputable def homogeneousEvaluation {X : Scheme.{u}} (D : Stacks.LineBundle.Situation.{u})
    (π : X ⟶ D.X) (φ : Under.mk D.algebraSheaf.hom.hom ⟶ Under.mk π.c) (n : ℤ) :
    D.symmetricAlgebra.piece n ⟶ (Scheme.Modules.pushforward π).obj (_root_.SheafOfModules.unit X.ringCatSheaf) := by
  refine ⟨{ app := ?_, naturality := ?_ }⟩
  · intro U
    let M : ModuleCat.{u} (D.X.ringCatSheaf.obj.obj U) := (D.symmetricAlgebra.piece n).val.obj U
    let A : ModuleCat.{u} (D.X.ringCatSheaf.obj.obj U) :=
      ((Scheme.Modules.pushforward π).obj (_root_.SheafOfModules.unit X.ringCatSheaf)).val.obj U
    refine ConcreteCategory.ofHom (X := M) (Y := A)
      { toFun := fun x => (φ.right.app U).hom (D.algebraSheafIncl n U.unop x)
        map_add' := ?_
        map_smul' := ?_ }
    · intro x y
      rw [show D.algebraSheafIncl n U.unop (x+y) = _ from
        Stacks.RelativeSpec.ungradedAlgebraSheafIncl_add D.X _ D.symmetricAlgebra_mul_comm n U.unop x y]
      exact map_add _ _ _
    · intro a x
      rw [D.algebraSheafIncl_smul, map_mul]
      exact congrArg (fun b => b * (φ.right.app U).hom (D.algebraSheafIncl n U.unop x))
        (ConcreteCategory.congr_hom (NatTrans.congr_app φ.w U) a)
  · intro U V f
    ext x
    have h := Stacks.RelativeSpec.ungradedAlgebraSheafIncl_restrict D.X _ D.symmetricAlgebra_mul_comm
      n f.unop.le x
    exact (congrArg (φ.right.app V).hom h.symm).trans
      (ConcreteCategory.congr_hom (φ.right.naturality f) (D.algebraSheafIncl n U.unop x))

/-- Restriction of multiplication in an arbitrary sheaf algebra to the genuine second symmetric power
of the minus-two line. Its normalization follows the degree-one identification in the public statement. -/
theorem exists_symmetricSquareEvaluation {k : Type u} [Field k] {X : Scheme.{u}}
    (π : X ⟶ DoubleSolidBase k)
    (i : doubleSolidTwist k (-2) ⟶ (Scheme.Modules.pushforward π).obj (_root_.SheafOfModules.unit X.ringCatSheaf)) :
    ∃ q : (doubleSolidLineSituation k).symmetricAlgebra.piece (2 : ℤ) ⟶
      (Scheme.Modules.pushforward π).obj (_root_.SheafOfModules.unit X.ringCatSheaf),
    ∀ (U : (DoubleSolidBase k).Opens) (x y : Γ(doubleSolidTwist k (-2), U)),
      let D := doubleSolidLineSituation k
      let e := (D.symmetricPieceIsoTensorPower 1).inv.val.app (op U)
      (q.val.app (op U) ((D.symmetricAlgebra.mul 1 1).app (op U) (e x) (e y)) : Γ(X, π ⁻¹ᵁ U)) =
        oddFunction π i U x * oddFunction π i U y := by
  let D := doubleSolidLineSituation k
  let e := D.symmetricPieceIsoTensorPower 1
  let m := D.symmetricAlgebraGen ≫ e.hom ≫ i
  let φ := (D.algebraPairEquiv π).symm m
  have hm : D.algebraPairEquiv π φ = m := (D.algebraPairEquiv π).apply_symm_apply m
  refine ⟨homogeneousEvaluation D π φ 2, ?_⟩
  intro U x y
  have eval1 (a : Γ(doubleSolidTwist k (-2), U)) :
      (φ.right.app (op U)).hom (D.algebraSheafIncl 1 U (e.inv.val.app (op U) a)) =
        oddFunction π i U a := by
    let b := e.inv.val.app (op U) a
    let c := D.symmetricAlgebraGenIso.inv.val.app (op U) b
    have hgen : D.symmetricAlgebraGen.val.app (op U) c = b := by
      rw [D.symmetricAlgebraGen_eq]
      exact congrArg (fun h => h.val.app (op U) b) D.symmetricAlgebraGenIso.inv_hom_id
    have hval : e.hom.val.app (op U) b = a :=
      congrArg (fun h => h.val.app (op U) a) e.inv_hom_id
    have hφ := (congrArg (fun z => (φ.right.app (op U)).hom (D.algebraSheafIncl 1 U z))
      hgen.symm).trans (D.algebraPairEquiv_val_app π φ U c).symm
    have hcoordinate := congrArg
      (fun f : D.L ⟶ (Scheme.Modules.pushforward π).obj (_root_.SheafOfModules.unit X.ringCatSheaf) =>
        (f.val.app (op U) c : X.presheaf.obj (op (π ⁻¹ᵁ U)))) hm
    exact hφ.trans (hcoordinate.trans (congrArg (oddFunction π i U)
      ((congrArg (e.hom.val.app (op U)) hgen).trans hval)))
  change (φ.right.app (op U)).hom (D.algebraSheafIncl 2 U
    ((D.symmetricAlgebra.mul 1 1).app (op U) (e.inv.val.app (op U) x) (e.inv.val.app (op U) y))) = _
  let b := e.inv.val.app (op U)
  have hprod := congrArg (φ.right.app (op U)).hom
    (D.algebraSheafIncl_mul 1 1 U (b x) (b y)).symm
  exact hprod.trans ((map_mul (φ.right.app (op U)).hom _ _).trans
    (congrArg₂ (fun a b : X.presheaf.obj (op (π ⁻¹ᵁ U)) => a * b) (eval1 x) (eval1 y)))

end FanoThreefolds

end

section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open Stacks.AffineAlgebraEquivalence (pushforwardAlgebra isQuasicoherent_pushforwardAlgebra)

universe u
namespace FanoThreefolds

private noncomputable abbrev directUnit {S X : Scheme.{u}} (π : X ⟶ S) : S.Modules :=
  (Scheme.Modules.pushforward π).obj (doubleCoverStructure X)

private theorem coordinate_product {k : Type u} [Field k] {X : Scheme.{u}}
    (π : X ⟶ DoubleSolidBase k) (F : polyGrading k 3 4) (i : doubleSolidTwist k (-2) ⟶ directUnit π)
    (hm : ∀ (U : (DoubleSolidBase k).Opens) (x y : Γ(doubleSolidTwist k (-2), U)),
      oddFunction π i U x * oddFunction π i U y = π.app U (doubleSolidOddProduct F U x y))
    (U : (DoubleSolidBase k).Opens) (a b : Γ(DoubleSolidBase k, U))
    (x y : Γ(doubleSolidTwist k (-2), U)) :
    (π.app U a + oddFunction π i U x) * (π.app U b + oddFunction π i U y) =
      π.app U (a*b + doubleSolidOddProduct F U x y) + oddFunction π i U (a • y + b • x) := by
  have scal (r : Γ(DoubleSolidBase k, U)) (z : Γ(doubleSolidTwist k (-2), U)) :
      oddFunction π i U (r • z) = π.app U r * oddFunction π i U z :=
    (i.val.app (op U)).hom.map_smul r z
  have add (y z : Γ(doubleSolidTwist k (-2), U)) :
      oddFunction π i U (y+z) = oddFunction π i U y + oddFunction π i U z :=
    (i.val.app (op U)).hom.map_add y z
  rw [add_mul, mul_add, mul_add, hm, add, scal, scal, map_add, map_mul]
  ring

private theorem iso_commutes {S X Y : Scheme.{u}} (π : X ⟶ S) (p : Y ⟶ S)
    (N : S.Modules) (i : N ⟶ directUnit π) (j : N ⟶ directUnit p)
    (e : directUnit π ≅ doubleCoverStructure S ⊞ N)
    (g : directUnit p ≅ doubleCoverStructure S ⊞ N)
    (ei : biprod.inl ≫ e.inv = doubleCoverUnitHom π)
    (ej : biprod.inr ≫ e.inv = i)
    (gi : biprod.inl ≫ g.inv = doubleCoverUnitHom p)
    (gj : biprod.inr ≫ g.inv = j) :
    doubleCoverUnitHom π ≫ (e ≪≫ g.symm).hom = doubleCoverUnitHom p ∧
    i ≫ (e ≪≫ g.symm).hom = j := by
  constructor
  · rw [← ei, ← gi]
    simp
  · rw [← ej, ← gj]
    simp

private noncomputable def pushforwardAlgebraIsoOfCoordinates {k : Type u} [Field k]
    {X Y : Scheme.{u}} (π : X ⟶ DoubleSolidBase k) (p : Y ⟶ DoubleSolidBase k)
    (F : polyGrading k 3 4) (hx : HasQuarticPushforwardAlgebra π F)
    (hy : HasQuarticPushforwardAlgebra p F) :
    pushforwardAlgebra π ≅ pushforwardAlgebra p := by
  classical
  let N := doubleSolidTwist k (-2)
  let i := hx.choose
  let j := hy.choose
  obtain ⟨hi, mi⟩ := hx.choose_spec
  obtain ⟨hj, mj⟩ := hy.choose_spec
  let b₁ := doubleCoverModuleIsoOfCoordinates π N i hi
  let b₂ := doubleCoverModuleIsoOfCoordinates p N j hj
  let e : directUnit π ≅ directUnit p := b₁ ≪≫ b₂.symm
  obtain ⟨ee,eo⟩ := iso_commutes π p N i j b₁ b₂
    (doubleCoverModuleIsoOfCoordinates_even π N i hi) (doubleCoverModuleIsoOfCoordinates_odd π N i hi)
    (doubleCoverModuleIsoOfCoordinates_even p N j hj) (doubleCoverModuleIsoOfCoordinates_odd p N j hj)
  let φ (U : (DoubleSolidBase k).Opens) (x : X.presheaf.obj (op (π ⁻¹ᵁ U))) :
      Y.presheaf.obj (op (p ⁻¹ᵁ U)) := e.hom.val.app (op U) x
  have base (U : (DoubleSolidBase k).Opens) (a : Γ(DoubleSolidBase k, U)) :
      φ U (π.app U a) = p.app U a :=
    congrArg (fun f : doubleCoverStructure (DoubleSolidBase k) ⟶ directUnit p =>
      f.val.app (op U) a) ee
  have odd (U : (DoubleSolidBase k).Opens) (x : Γ(N,U)) :
      φ U (oddFunction π i U x) = oddFunction p j U x :=
    congrArg (fun f : N ⟶ directUnit p => f.val.app (op U) x) eo
  have one (U : (DoubleSolidBase k).Opens) : φ U 1 = 1 := by
    exact (congrArg (φ U) (π.app U).hom.map_one.symm).trans
      ((base U 1).trans (p.app U).hom.map_one)
  have coords (U : (DoubleSolidBase k).Opens) (a : Γ(DoubleSolidBase k, U)) (x : Γ(N, U)) :
      φ U (π.app U a + oddFunction π i U x) = p.app U a + oddFunction p j U x :=
    ((e.hom.val.app (op U)).hom.map_add _ _).trans (congrArg₂
      (fun v w : Y.presheaf.obj (op (p ⁻¹ᵁ U)) => v+w) (base U a) (odd U x))
  have prod (U : (DoubleSolidBase k).Opens) (z t : Γ(X, π ⁻¹ᵁ U)) :
      φ U (z*t) = φ U z * φ U t := by
    obtain ⟨⟨a,x⟩,rfl⟩ := (hi U).2 z
    obtain ⟨⟨b,y⟩,rfl⟩ := (hi U).2 t
    exact (congrArg (φ U) (coordinate_product π F i mi U a b x y)).trans
      ((coords U _ _).trans ((coordinate_product p F j mj U a b x y).symm.trans
        (congrArg₂ (fun v w : Y.presheaf.obj (op (p ⁻¹ᵁ U)) => v*w)
          (coords U a x).symm (coords U b y).symm)))
  let A := pushforwardAlgebra π
  let B := pushforwardAlgebra p
  let ψ : A ⟶ B := Stacks.RelativeSpec.AlgebraSheaf.homOfMultiplicative
    (A := A) (B := B) e.hom (fun U => one U.unop) (fun U => prod U.unop)
  letI (U : (DoubleSolidBase k).Opensᵒᵖ) : IsIso (ψ.right.hom.app U) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (((_root_.SheafOfModules.evaluation (DoubleSolidBase k).ringCatSheaf U).mapIso e).toLinearEquiv.bijective)
  letI : IsIso ψ.right.hom := NatIso.isIso_of_isIso_app _
  let es : A.right ≅ B.right := ObjectProperty.isoMk _ (asIso ψ.right.hom)
  exact Under.isoMk es (Under.w ψ)

/-- Equal quartic multiplication data determine the affine double cover over the original base. -/
theorem quarticCoverIsoOfPushforwardAlgebra {k : Type u} [Field k] {X : Scheme.{u}}
    (π : X ⟶ DoubleSolidBase k) [IsAffineHom π] (F : polyGrading k 3 4)
    (hx : HasQuarticPushforwardAlgebra π F) :
    ∃ e : X ≅ QuarticDoubleCover F, e.hom ≫ quarticDoubleProjection F = π := by
  let p := quarticDoubleProjection F
  letI : IsAffineHom p := MMP.Mori.isAffineHom_cyclicCoverToBase _ _ _
  let A := pushforwardAlgebra p
  letI : Stacks.RelativeSpec.AlgebraSheaf.IsQuasicoherent A := isQuasicoherent_pushforwardAlgebra p
  let ea := pushforwardAlgebraIsoOfCoordinates π p F hx (quarticDoubleProjection_hasAlgebra F)
  let e := relativeSpecOverIsoOfAlgebraIso π A ea ≪≫
    (relativeSpecOverIsoOfAlgebraIso p A (Iso.refl _)).symm
  exact ⟨(Over.forget _).mapIso e, Over.w e.hom⟩

end FanoThreefolds

end

