import FanoThreefolds.NativeGenusBoundPlaneProductMap
import FanoThreefolds.NativeGenusBoundPointJets
import FanoThreefolds.NativeGenusBoundPointNef

/-! Cubic restriction to the actual exceptional plane at the original point. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.Picard (schemePullbackClassHom)
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf picardClass)
open ProjectiveSpectrum.Proj (twistingSheaf)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Point
open Products Flag

attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] PanelG.RegularCut.cutBaseInvertible
@[instance_reducible] noncomputable local instance cubicRestrictionTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Y Z : Scheme.{u}}

set_option maxHeartbeats 450000 in
private theorem cubic_onto (s : X ⟶ Spec (.of k)) [IsProper s]
    (j : Z ⟶ X) (D : X.IdealSheafData) [IsEffectiveCartierDivisor D] (jd : j.ker = D)
    (a : X.picardGroup) (cost : sections s (a - picardClass D) + 10 ≤ sections s a)
    (R : globalSectionsOverField k s (picardRep a) →ₗ[k] PlaneForms k 3)
    (van : ∀ x, R x = 0 ↔ recognitionRestriction s (picardRep a) j x = 0) :
    Function.Surjective R := by
  let M := picardRep a
  let L := picardRep (a - picardClass D)
  letI im : Stacks.Ample.IsInvertibleModule X M := isInvertible_picardRep a
  letI il : Stacks.Ample.IsInvertibleModule X L := isInvertible_picardRep _
  letI : M.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k s M
  letI : L.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k s L
  letI : FiniteDimensional k (globalSectionsOverField k s M) := recognitionSectionsFinite s M
  letI : FiniteDimensional k (globalSectionsOverField k s L) := recognitionSectionsFinite s L
  letI : Module.Finite k (PlaneForms k 3) :=
    Module.Finite.of_fg (MvPolynomial.homogeneousSubmodule_fg (Fin 3) k 3)
  have cm : pointLineClass M = a := picardClass_picardRep _
  have cl : pointLineClass L = a - picardClass D := picardClass_picardRep _
  have eq : pointLineClass L + picardClass D = pointLineClass M := by
    rw [cm,cl,sub_add_cancel]
  obtain ⟨e⟩ := (X.picardClass_eq_iff _ _ _ _).mp
    ((Stacks.SheafOfModules.picardClass_schemeTensor X L (divisorSheaf D) il
      (Stacks.Divisors.isInvertible_invertibleSheaf_picard D)).trans eq)
  let f := (globalSectionsOverFieldMap k s (fixedResidualMultiply L D ≫ e.hom)).hom
  have inc : LinearMap.ker R ≤ LinearMap.range f := by
    intro x hx
    have zero := (van x).mp (LinearMap.mem_ker.mp hx)
    have fac : pullbackGlobalSections j M x = 0 :=
      (pullbackGlobalSections_eq_pullbackSectionTop j M x).trans zero
    have mem := (pullbackSection_eq_zero_iff_factorsThrough_zeroScheme X M x j).mp fac
    rw [factorsThrough_ideal_iff_ideal_le_ker,jd] at mem
    exact (divide_cartier L M D e).2 x mem
  have left : sections s (a - picardClass D) =
      (Module.finrank k (globalSectionsOverField k s L) : ℤ) :=
    (congrArg (sections s) cl.symm).trans (sections_global s L il)
  have right : sections s a = (Module.finrank k (globalSectionsOverField k s M) : ℤ) :=
    (congrArg (sections s) cm.symm).trans (sections_global s M im)
  rw [left,right] at cost
  have ker := (Submodule.finrank_mono inc).trans f.finrank_range_le
  have dim : Module.finrank k (PlaneForms k 3) = 10 := by
    rw [PlaneForms,MvPolynomial.finrank_homogeneousSubmodule,Fintype.card_fin]; decide
  have rk : Module.finrank k (LinearMap.range R) + Module.finrank k (LinearMap.ker R) =
      Module.finrank k (globalSectionsOverField k s M) := R.finrank_range_add_finrank_ker
  apply LinearMap.range_eq_top.mp
  exact Submodule.eq_top_of_finrank_eq (le_antisymm (LinearMap.range R).finrank_le (by omega))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 650000 in
theorem cubic_restriction [IsLocallyNoetherian Y]
    (s : Y ⟶ Spec (.of k)) [IsProper s] [Smooth s] [SmoothOfRelativeDimension 3 s]
    (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p] (hp : p ≫ s = 𝟙 _)
    (h : Y.picardGroup)
    (cost : sections (blowUpToBase p.ker ≫ s) (markedClass p h 1 4) + 10 ≤
      sections (blowUpToBase p.ker ≫ s) (markedClass p h 1 3)) :
    let q := blowUpToBase p.ker ≫ s
    let M := picardRep (markedClass p h 1 3)
    ∃ R : globalSectionsOverField k q M →ₗ[k] PlaneForms k 3,
    ∃ S : globalSectionsOverField k q (M ⊗ M) →ₗ[k] MvPolynomial (Fin 3) k,
      Function.Surjective R ∧
      ∀ x y, S (productMap q M x y) = (R x).val * (R y).val := by
  let f := blowUpToBase p.ker
  let q := f ≫ s
  let D := exceptionalIdeal p.ker
  let E := picardClass D
  let B := schemePullbackClassHom f h
  let a := markedClass p h 1 3
  let M := picardRep a
  letI : IsProper q := inferInstanceAs (IsProper (blowUpToBase p.ker ≫ s))
  letI im : Stacks.Ample.IsInvertibleModule _ M := isInvertible_picardRep a
  obtain ⟨u,w,⟨twist⟩⟩ := exceptional_plane s p hp
  let j := u.hom ≫ D.subschemeι
  let r := schemePullbackClassHom j
  have tri : j ≫ f = projToSpecCoeff k 2 ≫ p := (Category.assoc _ _ _).trans w
  have face : j ≫ q = projToSpecCoeff k 2 := by
    unfold q
    rw [← Category.assoc,tri,Category.assoc,hp,Category.comp_id]
  have ker : j.ker = D := (Scheme.Hom.ker_comp_of_isIso u.hom D.subschemeι).trans D.ker_subschemeι
  obtain ⟨triv,neg⟩ := plane_classes p j tri twist h
  have rb : r B = 0 := triv
  have re : r E = -planeTwistClass k 1 := neg
  let P := AlgebraicGeometry.Proj (polyGrading k 2)
  let T : P.Modules := twistingSheaf (polyGrading k 2) 3
  let N := (Scheme.Modules.pullback j).obj M
  letI inN : Stacks.Ample.IsInvertibleModule P N := isInvertible_pullbackObj j M
  have base : r (pointLineClass M) = pointLineClass N :=
    DelPezzo.CubicPicard.pullbackClass_of_iso j M N im inN (Iso.refl _)
  have cls : pointLineClass M = a := picardClass_picardRep a
  have pull : pointLineClass N = planeTwistClass k 3 := by
    rw [← base,cls]
    change r ((1 : ℤ) • B - (3 : ℤ) • E) = _
    rw [one_smul,map_sub,map_zsmul,rb,re,smul_neg,zero_sub,neg_neg]
    exact plane_twist_multiple k 3
  obtain ⟨e⟩ := (P.picardClass_eq_iff N T inN (planeTwistInv k 3)).mp pull
  obtain ⟨R,S,van,prod⟩ := plane_product_map q M j face e
  refine ⟨R,S,cubic_onto q j D ker a ?_ R van,prod⟩
  have diff : a - picardClass D = markedClass p h 1 4 := by
    change (1 : ℤ) • B - (3 : ℤ) • E - E = (1 : ℤ) • B - (4 : ℤ) • E
    have scale : (4 : ℤ) • E = (3 : ℤ) • E + E := by
      rw [show (4 : ℤ) = 3+1 by decide,add_smul,one_smul]
    rw [sub_sub,scale]
  rw [diff]
  exact cost

end FanoThreefolds.PanelE.GenusBound.Point
