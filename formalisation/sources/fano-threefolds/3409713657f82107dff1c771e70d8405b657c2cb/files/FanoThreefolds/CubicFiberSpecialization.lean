import FanoThreefolds.CubicFiberParameterFrame
import FanoThreefolds.CubicFiberFieldTuples
import FanoThreefolds.CubicFiberFamilyFlat
import StacksFrontier.AlgebraicGeometry.PullbackTensorIso.Sections
import StacksFrontier.AlgebraicGeometry.SectionProduct.Tensor
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeUnits

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open Stacks.ProjectiveCohomology (projModelTwistTransport)
open Stacks.ProjectiveSpace.Cohomology
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelB.CubicFamily
noncomputable section

attribute [local instance] FanoThreefolds.recognitionDivisorInvertible

private def composePullback {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) {r : A ⟶ C}
    (w : f ≫ g = r) (M : C.Modules) :
    (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M) ≅
      (Scheme.Modules.pullback r).obj M :=
  (Scheme.Modules.pullbackComp f g).app M ≪≫ (Scheme.Modules.pullbackCongr w).app M

private theorem composePullback_section {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    {r : A ⟶ C} (w : f ≫ g = r) (M : C.Modules) (a : Γ(M,⊤)) :
    (composePullback f g w M).hom.app ⊤ (pullbackGlobalSections f _ (pullbackGlobalSections g M a)) =
      pullbackGlobalSections r M a := by
  subst r
  exact ConcreteCategory.congr_hom (pullbackGlobalSections_comp_hom f g M) a

private theorem mappedPullback_section {A B : Scheme.{u}} (f : A ⟶ B) {M N : B.Modules}
    (t : M ≅ N) (a : Γ(M,⊤)) :
    ((Scheme.Modules.pullback f).mapIso t).hom.app ⊤ (pullbackGlobalSections f M a) =
      pullbackGlobalSections f N (t.hom.app ⊤ a) :=
  (Stacks.AlgebraicGeometry.IdealOfClosedSubscheme.pullbackGlobalSections_naturality f t.hom a).symm

private theorem pullbackComp_inv_section {A B C : Scheme.{u}} (g : A ⟶ B) (h : B ⟶ C)
    (L : C.Modules) (t : Γ(L,⊤)) :
    ((Scheme.Modules.pullbackComp g h).app L).inv.app ⊤ (pullbackGlobalSections (g ≫ h) L t) =
      pullbackGlobalSections g _ (pullbackGlobalSections h L t) := by
  rw [← ConcreteCategory.congr_hom (pullbackGlobalSections_comp_hom g h L) t]
  exact congrArg (fun m : (Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback h).obj L) ⟶ _ =>
    m.app ⊤ (pullbackGlobalSections g _ (pullbackGlobalSections h L t))) ((Scheme.Modules.pullbackComp g h).app L).hom_inv_id

private theorem trans_section {X : Scheme.{u}} {A B C : X.Modules} (i : A ≅ B) (j : B ≅ C)
    {a : Γ(A,⊤)} {b : Γ(B,⊤)} {c : Γ(C,⊤)}
    (hi : i.hom.app ⊤ a = b) (hj : j.hom.app ⊤ b = c) :
    (i ≪≫ j).hom.app ⊤ a = c :=
  (congrArg (j.hom.app ⊤) hi).trans hj

private theorem mapped_section_of_eq {X Y : Scheme.{u}} (m : X ⟶ Y) {A B : Y.Modules}
    (i : A ≅ B) {a : Γ(A,⊤)} {b : Γ(B,⊤)} (hi : i.hom.app ⊤ a = b) :
    ((Scheme.Modules.pullback m).mapIso i).hom.app ⊤ (pullbackGlobalSections m A a) =
      pullbackGlobalSections m B b :=
  (mappedPullback_section m i a).trans (congrArg (pullbackGlobalSections m B) hi)

variable (k K : Type u) [Field k] [Field K] [Algebra k K]
variable {p : Spec (.of K) ⟶ coefficientProjectiveSpace k}
variable (base : p ≫ coefficientStructure k = scalarStructure k K)

local notation "W" => ambientProjectiveSpace K
local notation "G" => projToSpecCoeff K 4
local notation "f" => ambientFiberMap k K p base

def ambientFactor :
    (Scheme.Modules.pullback f).obj (pulledAmbientLine k) ≅ ambientCubicLine K :=
  composePullback f (firstProjection k) (ambientFiberMap_first k K base) _ ≪≫
    projModelTwistTransport 4 (algebraMap k K) 3

theorem ambientFactor_monomial (e : CubicExponents) :
    (ambientFactor k K base).hom.app ⊤
      (pullbackGlobalSections f _ (pullbackGlobalSections (firstProjection k) _
        (degreeSection _ 3 (monomialCubic k e)))) =
      degreeSection _ 3 (monomialCubic K e) := by
  exact trans_section _ _ (composePullback_section f (firstProjection k)
    (ambientFiberMap_first k K base) (ambientCubicLine k) (degreeSection _ 3 (monomialCubic k e)))
    (ambient_cubic_monomial k K e)

variable (v : (Scheme.Modules.pullback p).obj (coefficientLine k) ≅ Stacks.Ample.unitModule (Spec (.of K)))

def coefficientFactor :
    (Scheme.Modules.pullback f).obj (pulledCoefficientLine k) ≅ Stacks.Ample.unitModule W :=
  composePullback f (secondProjection k) (ambientFiberMap_second k K base) _ ≪≫
    ((Scheme.Modules.pullbackComp G p).app _).symm ≪≫
    (Scheme.Modules.pullback G).mapIso v ≪≫ Scheme.Modules.pullbackUnitIso G

theorem coefficientFactor_value (e : CubicExponents) (c : K)
    (value : (Scheme.ΓSpecIso (.of K)).hom.hom
        (show Γ(Spec (.of K),⊤) from v.hom.app ⊤ (fieldCoefficientSection p e)) = c) :
    (coefficientFactor k K base v).hom.app ⊤
      (pullbackGlobalSections f _ (pullbackGlobalSections (secondProjection k) _
        (degreeSection _ 1 (coefficientLinearForm k e)))) =
      (show Γ(Stacks.Ample.unitModule W,⊤) from coeffScalar K 4 c) := by
  let t : Γ(coefficientLine k,⊤) := degreeSection _ 1 (coefficientLinearForm k e)
  let b : Γ(Spec (.of K),⊤) := v.hom.app ⊤ (fieldCoefficientSection p e)
  have bval : b = (Scheme.ΓSpecIso (.of K)).inv.hom c := by
    rw [← value]
    exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of K)).hom_inv_id b).symm
  refine trans_section _ _ (composePullback_section f (secondProjection k)
    (ambientFiberMap_second k K base) (coefficientLine k) t) ?_
  refine trans_section _ _ (pullbackComp_inv_section G p (coefficientLine k) t) ?_
  refine trans_section _ _ (mapped_section_of_eq G v bval) ?_
  exact (Stacks.ClosedSubscheme.pullbackUnitIso_hom_app_pullbackSect G ⊤ ⊤ (by simp)
    ((Scheme.ΓSpecIso (.of K)).inv.hom c)).trans
    (DFunLike.congr_fun (ΓSpecIso_inv_comp_appLE_hom_eq_coeffScalar K 4) c)

private def tensorFrame {X Y : Scheme.{u}} (m : X ⟶ Y) (A B : Y.Modules) (L : X.Modules)
    (i : (Scheme.Modules.pullback m).obj A ≅ L)
    (j : (Scheme.Modules.pullback m).obj B ≅ Scheme.unitModule X) :
    (Scheme.Modules.pullback m).obj (Scheme.Modules.tensorObj A B) ≅ L :=
  Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso m A B ≪≫
    Stacks.SheafOfModules.Invertible.tensorProductIso X.presheaf X.ringCatSheaf.property i j ≪≫
    Stacks.SheafOfModules.Invertible.tensorProductRightUnitor X.presheaf X.ringCatSheaf.property L

private theorem tensorFrame_section {X Y : Scheme.{u}} (m : X ⟶ Y) (A B : Y.Modules) (L : X.Modules)
    (i : (Scheme.Modules.pullback m).obj A ≅ L)
    (j : (Scheme.Modules.pullback m).obj B ≅ Scheme.unitModule X)
    (a : Γ(A,⊤)) (b : Γ(B,⊤)) (x : Γ(L,⊤)) (r : Γ(X,⊤))
    (hx : i.hom.app ⊤ (pullbackGlobalSections m A a) = x)
    (hr : j.hom.app ⊤ (pullbackGlobalSections m B b) = (show Γ(Scheme.unitModule X,⊤) from r)) :
    (tensorFrame m A B L i j).hom.app ⊤ (pullbackGlobalSections m (Scheme.Modules.tensorObj A B)
      (Stacks.SheafOfModules.tensorSectionsAt Y.presheaf Y.ringCatSheaf.property (op ⊤) A B a b)) =
      r • x := by
  let O := Scheme.unitModule X
  let product (v : Γ(L,⊤)) (s : Γ(O,⊤)) : Γ(Scheme.Modules.tensorObj L O,⊤) :=
    Stacks.SheafOfModules.tensorSectionsAt X.presheaf X.ringCatSheaf.property (op ⊤) L O v s
  let one : Γ(O,⊤) := (1 : Γ(X,⊤))
  have scaled : r • one = (show Γ(O,⊤) from r) := mul_one r
  have scalar : product x (show Γ(O,⊤) from r) = r • product x one := by
    have h := Stacks.SectionProduct.tensorSectionsAt_smul_smul L O (1 : Γ(X,⊤)) r x one
    change product ((1 : Γ(X,⊤)) • x) (r • one) = (1 * r) • product x one at h
    simpa only [one_smul, scaled, one_mul] using h
  let unitor : Scheme.Modules.tensorObj L O ≅ L :=
    Stacks.SheafOfModules.Invertible.tensorProductRightUnitor X.presheaf X.ringCatSheaf.property L
  have unit : unitor.hom.app ⊤ (product x one) = x :=
    Stacks.SheafOfModules.tensorSections_rightUnitorAt X.presheaf X.ringCatSheaf.property (op ⊤) L x
  refine trans_section _ _ (Stacks.PullbackTensorIso.pullbackGlobalSections_tensorSectionsAt m A B a b) ?_
  refine trans_section _ unitor ((Stacks.SheafOfModules.tensorSections_tensorProductIsoAt
    X.presheaf X.ringCatSheaf.property (op ⊤) _ _ _ _ i j
    (pullbackGlobalSections m A a) (pullbackGlobalSections m B b)).trans (congrArg₂ product hx hr)) ?_
  exact (congrArg (unitor.hom.app ⊤) scalar).trans
    ((Scheme.Modules.Hom.app_smul unitor.hom r (product x one)).trans (congrArg (r • ·) unit))

/-- Trivializing the coefficient factor identifies the pullback of the universal
line with the genuine cubic twist on the original ambient space over K. -/
def specializedLine : (Scheme.Modules.pullback f).obj (universalLine k) ≅ ambientCubicLine K :=
  tensorFrame f (pulledAmbientLine k) (pulledCoefficientLine k) (ambientCubicLine K)
    (ambientFactor k K base) (coefficientFactor k K base v)

/-- In a chosen trivialization, each tensor summand specializes to its scalar
coefficient times the indicated ambient monomial. -/
theorem specializedTerm (e : CubicExponents) (c : K)
    (value : (Scheme.ΓSpecIso (.of K)).hom.hom
        (show Γ(Spec (.of K),⊤) from v.hom.app ⊤ (fieldCoefficientSection p e)) = c) :
    let A := pulledAmbientLine k
    let B := pulledCoefficientLine k
    let a := pullbackGlobalSections (firstProjection k) (ambientCubicLine k) (degreeSection _ 3 (monomialCubic k e))
    let b := pullbackGlobalSections (secondProjection k) (coefficientLine k) (degreeSection _ 1 (coefficientLinearForm k e))
    let ab := Stacks.SheafOfModules.tensorSectionsAt (productScheme k).presheaf
      (productScheme k).ringCatSheaf.property (op ⊤) A B a b
    (specializedLine k K base v).hom.app ⊤ (pullbackGlobalSections f (universalLine k) ab) =
      degreeSection (polyGrading K 4) 3 (c • monomialCubic K e) := by
  intro A B a b ab
  exact (tensorFrame_section f A B (ambientCubicLine K) (ambientFactor k K base)
    (coefficientFactor k K base v) a b (degreeSection _ 3 (monomialCubic K e))
    (coeffScalar K 4 c) (ambientFactor_monomial k K base e) (coefficientFactor_value k K base v e c value)).trans
    (degreeSection_smul K 4 3 c (monomialCubic K e))

/-- The fibre of the universal ideal is the actual ideal of the reconstructed
homogeneous cubic. This is an equality of ideals on P⁴ over K. -/
theorem universalIdeal_specializes_in_frame (F : polyGrading K 4 3)
    (values : ∀ e : CubicExponents, (Scheme.ΓSpecIso (.of K)).hom.hom
        (show Γ(Spec (.of K),⊤) from v.hom.app ⊤ (fieldCoefficientSection p e)) = coefficientTuple K F (0,e)) :
    (universalIdeal k).comap f = cubicIdeal K F := by
  let t := specializedLine k K base v
  have sectionEq : t.hom.app ⊤ (pullbackGlobalSections f (universalLine k) (universalSection k)) =
      degreeSection (polyGrading K 4) 3 F := by
    let term (e : CubicExponents) : Γ(universalLine k,⊤) :=
      Stacks.SheafOfModules.tensorSectionsAt (productScheme k).presheaf
        (productScheme k).ringCatSheaf.property (op ⊤) (pulledAmbientLine k) (pulledCoefficientLine k)
        (pullbackGlobalSections (firstProjection k) (ambientCubicLine k) (degreeSection _ 3 (monomialCubic k e)))
        (pullbackGlobalSections (secondProjection k) (coefficientLine k) (degreeSection _ 1 (coefficientLinearForm k e)))
    let specialize := (pullbackGlobalSections f (universalLine k) ≫ t.hom.app ⊤).hom
    let summand (e : CubicExponents) := F.val.coeff e.val • monomialCubic K e
    let sections : polyGrading K 4 3 →+ Γ(ambientCubicLine K,⊤) := (cubicSectionsLinear K).toAddMonoidHom
    have onTerm (e : CubicExponents) : specialize (term e) = sections (summand e) :=
      specializedTerm k K base v e _ (values e)
    have onSum : (∑ e, specialize (term e)) = ∑ e, sections (summand e) :=
      Finset.sum_congr rfl fun e _ => onTerm e
    exact (map_sum specialize term Finset.univ).trans (onSum.trans
      ((map_sum sections summand Finset.univ).symm.trans (congrArg sections (cubic_monomial_expansion F))))
  letI : Stacks.Ample.IsInvertibleModule W ((Scheme.Modules.pullback f).obj (universalLine k)) :=
    Stacks.Divisors.pullback_isInvertible f (universalLine k)
  letI : Stacks.Ample.IsInvertibleModule W (ambientCubicLine K) :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf _
      (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading K 4) 3
  exact (Stacks.Divisors.zeroScheme_pullback f (universalLine k) (universalSection k)).symm.trans
    ((Stacks.Divisors.zeroScheme_congr_iso t (pullbackGlobalSections f (universalLine k)
      (universalSection k))).symm.trans (congrArg (zeroScheme W (ambientCubicLine K)) sectionEq))

/-- The residue-field polynomial is nonzero at a normalized coefficient. -/
theorem everyFieldSpecialization : HasNonzeroCubicSpecializations k := by
  intro E _ _ q overField
  obtain ⟨F,e,w,nonzero,_,coords⟩ := exists_normalized_field_cubic q
  exact ⟨F,nonzero,universalIdeal_specializes_in_frame k E overField w F coords⟩

theorem universalRelativeCartier :
    Stacks.Divisors.IsRelativeEffectiveCartierDivisor (secondProjection k) (universalIdeal k) :=
  universalIdeal_relativeCartier_of_specializations k (everyFieldSpecialization k)

theorem universalProjection_flat : Flat (universalProjection k) :=
  (universalRelativeCartier k).2

variable (F : polyGrading K 4 3) (a : CoefficientIndex) (ha : coefficientTuple K F a ≠ 0)
local notation "qF" => parameterPoint k K F a ha
local notation "z" => Points.zeroSpacePoint K
local notation "g" => coefficientLineMap (coefficientTuple K F) a ha
local notation "h" => coefficientScalarMap k K

def prescribedCoefficientFrame : (Scheme.Modules.pullback qF).obj (coefficientLine k) ≅
    Stacks.Ample.unitModule (Spec (.of K)) :=
  ((Scheme.Modules.pullbackComp (z ≫ g) h).app _).symm ≪≫
    (Scheme.Modules.pullback (z ≫ g)).mapIso (coefficientScalarTwist k K 1) ≪≫
    ((Scheme.Modules.pullbackComp z g).app _).symm ≪≫
    (Scheme.Modules.pullback z).mapIso (tupleTwist (coefficientTuple K F) a ha) ≪≫
    (Scheme.Modules.pullback z).mapIso (zeroLineFrame K).symm ≪≫ Scheme.Modules.pullbackUnitIso z

theorem prescribedCoefficientFrame_coordinate (e : CubicExponents) :
    (Scheme.ΓSpecIso (.of K)).hom.hom
      (show Γ(Spec (.of K),⊤) from
        (prescribedCoefficientFrame k K F a ha).hom.app ⊤ (fieldCoefficientSection qF e)) =
      coefficientTuple K F (0,e) := by
  let c := coefficientTuple K F (0,e)
  let t : Γ(coefficientLine k,⊤) := degreeSection _ 1 (coefficientLinearForm k e)
  have scalar : (z).appLE ⊤ ⊤ (by simp) (coeffScalar K 0 c) = (Scheme.ΓSpecIso (.of K)).inv.hom c := by
    have hz : (z).appTop = (z).appLE ⊤ ⊤ (by simp) := Scheme.Hom.app_eq_appLE _
    have hcomp : (projToSpecCoeff K 0).appTop ≫ (z).appTop = 𝟙 _ := by
      rw [← Scheme.Hom.comp_appTop, Points.zeroSpacePoint_is_over_field, Scheme.Hom.id_appTop]
    exact (congrArg (fun m : Γ(AlgebraicGeometry.Proj (polyGrading K 0),⊤) ⟶ Γ(Spec (.of K),⊤) =>
      m (coeffScalar K 0 c)) hz.symm).trans
      (ConcreteCategory.congr_hom hcomp ((Scheme.ΓSpecIso (.of K)).inv.hom c))
  have coord : (prescribedCoefficientFrame k K F a ha).hom.app ⊤ (fieldCoefficientSection qF e) =
      (show Γ(Stacks.Ample.unitModule (Spec (.of K)),⊤) from (Scheme.ΓSpecIso (.of K)).inv.hom c) := by
    refine trans_section _ _ (pullbackComp_inv_section (z ≫ g) h (coefficientLine k) t) ?_
    refine trans_section _ _ (mapped_section_of_eq (z ≫ g) (coefficientScalarTwist k K 1)
      (coefficientScalarTwist_coordinate k K e)) ?_
    refine trans_section _ _ (pullbackComp_inv_section z g (coefficientLine K)
      (degreeSection _ 1 (coefficientLinearForm K e))) ?_
    refine trans_section _ _ (mapped_section_of_eq z (tupleTwist (coefficientTuple K F) a ha)
      (tupleTwist_coordinate K (coefficientTuple K F) a ha e)) ?_
    refine trans_section _ _ (mapped_section_of_eq z (zeroLineFrame K).symm (zeroLineFrame_inv_coordinate K c)) ?_
    exact (Stacks.ClosedSubscheme.pullbackUnitIso_hom_app_pullbackSect z ⊤ ⊤ (by simp)
      (show Γ(Scheme.unitModule (AlgebraicGeometry.Proj (polyGrading K 0)),⊤) from coeffScalar K 0 c)).trans scalar
  exact (congrArg (Scheme.ΓSpecIso (.of K)).hom.hom coord).trans
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of K)).inv_hom_id c)

/-- Over its specified coefficient point, the actual universal subscheme is cut
out by the original polynomial, including its ideal and section multiplicities. -/
theorem prescribedPolynomialFiber : HasCubicFiber k K F a ha := by
  apply hasCubicFiber_of_specialization
  exact universalIdeal_specializes_in_frame k K (parameterPoint_base F a ha)
    (prescribedCoefficientFrame k K F a ha) F (prescribedCoefficientFrame_coordinate k K F a ha)

end
end FanoThreefolds.PanelB.CubicFamily
