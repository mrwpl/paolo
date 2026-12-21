import FanoThreefolds.NativeGenusNineRecognitionPointData
import FanoThreefolds.NativeGenusBoundCubicRestriction

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.Picard (schemePullbackClassHom)
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf picardClass)
open ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open FanoThreefolds.PanelB (polarizationProduct)

universe u
namespace FanoThreefolds.PanelE.GenusNineRecognition
open GenusBound GenusBound.Point GenusBound.Products GenusBound.Flag

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
attribute [local instance] recognitionDivisorInvertible PanelG.RegularCut.cutBaseInvertible
@[instance_reducible] noncomputable local instance jetPlaneTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Y Z : Scheme.{u}}

set_option maxHeartbeats 520000 in
theorem jet_onto {n d : ℕ} (dim : Module.finrank k (PlaneForms k n) = d) (s : X ⟶ Spec (.of k)) [IsProper s]
    (j : Z ⟶ X) (D : X.IdealSheafData) [IsEffectiveCartierDivisor D] (jd : j.ker = D)
    (a : X.picardGroup) (cost : sections s (a - picardClass D) + (d : ℤ) ≤ sections s a)
    (R : globalSectionsOverField k s (picardRep a) →ₗ[k] PlaneForms k n)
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
  letI : Module.Finite k (PlaneForms k n) :=
    Module.Finite.of_fg (MvPolynomial.homogeneousSubmodule_fg (Fin 3) k n)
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
  have rk : Module.finrank k (LinearMap.range R) + Module.finrank k (LinearMap.ker R) =
      Module.finrank k (globalSectionsOverField k s M) := R.finrank_range_add_finrank_ker
  apply LinearMap.range_eq_top.mp
  exact Submodule.eq_top_of_finrank_eq (le_antisymm (LinearMap.range R).finrank_le (by omega))


/-- Read the first and second jets on the *same* exceptional plane. -/
theorem common_plane [IsLocallyNoetherian Y]
    (s : Y ⟶ Spec (.of k)) [IsProper s] [Smooth s] [SmoothOfRelativeDimension 3 s]
    (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p] (hp : p ≫ s = 𝟙 _)
    (h : Y.picardGroup) :
    let q := blowUpToBase p.ker ≫ s
    let P := AlgebraicGeometry.Proj (polyGrading k 2)
    ∃ j : P ⟶ blowUp p.ker, j ≫ q = projToSpecCoeff k 2 ∧ j.ker = exceptionalIdeal p.ker ∧
      IsClosedImmersion j ∧ ∀ d : ℕ, Nonempty ((Scheme.Modules.pullback j).obj (picardRep (markedClass p h 1 d)) ≅
        twistingSheaf (polyGrading k 2) (d : ℤ)) := by
  intro q P
  let f := blowUpToBase p.ker
  let D := exceptionalIdeal p.ker
  let E := picardClass D
  let B := schemePullbackClassHom f h
  obtain ⟨u,w,⟨twist⟩⟩ := exceptional_plane s p hp
  let j := u.hom ≫ D.subschemeι
  let r := schemePullbackClassHom j
  have tri : j ≫ f = projToSpecCoeff k 2 ≫ p := (Category.assoc _ _ _).trans w
  have face : j ≫ q = projToSpecCoeff k 2 := by
    change j ≫ (f ≫ s) = _
    rw [← Category.assoc,tri,Category.assoc,hp,Category.comp_id]
  have ker : j.ker = D := (Scheme.Hom.ker_comp_of_isIso u.hom D.subschemeι).trans D.ker_subschemeι
  obtain ⟨triv,neg⟩ := plane_classes p j tri twist h
  have rb : r B = 0 := triv
  have re : r E = -planeTwistClass k 1 := neg
  refine ⟨j,face,ker,inferInstance,?_⟩
  intro d
  let a := markedClass p h 1 d
  let M := picardRep a
  letI im : Stacks.Ample.IsInvertibleModule _ M := isInvertible_picardRep a
  let T : P.Modules := twistingSheaf (polyGrading k 2) (d : ℤ)
  let N := (Scheme.Modules.pullback j).obj M
  letI inN : Stacks.Ample.IsInvertibleModule P N := isInvertible_pullbackObj j M
  have base : r (pointLineClass M) = pointLineClass N :=
    DelPezzo.CubicPicard.pullbackClass_of_iso j M N im inN (Iso.refl _)
  have cls : pointLineClass M = a := picardClass_picardRep a
  have pull : pointLineClass N = planeTwistClass k d := by
    rw [← base,cls]
    change r ((1 : ℤ) • B - (d : ℤ) • E) = _
    rw [one_smul,map_sub,map_zsmul,rb,re,smul_neg,zero_sub,neg_neg]
    exact plane_twist_multiple k d
  exact (P.picardClass_eq_iff N T inN (planeTwistInv k d)).mp pull

theorem marked_steps (f : X ⟶ Y) (E : X.IdealSheafData) [IsEffectiveCartierDivisor E]
    (H : Y.Modules) [iH : Stacks.Ample.IsInvertibleModule Y H]
    (M N : X.Modules) [im : Stacks.Ample.IsInvertibleModule X M]
    [iN : Stacks.Ample.IsInvertibleModule X N]
    (cm : pointLineClass M = schemePullbackClassHom f (pointLineClass H) - (2 : ℤ) • picardClass E)
    (cn : pointLineClass N = schemePullbackClassHom f (pointLineClass H) - picardClass E) :
    Nonempty (M ⊗ divisorSheaf E ≅ N) ∧
    Nonempty (N ⊗ divisorSheaf E ≅ (Scheme.Modules.pullback f).obj H) := by
  let P := (Scheme.Modules.pullback f).obj H
  letI : Stacks.Ample.IsInvertibleModule X P := isInvertible_pullbackObj f H
  let ed := Stacks.Divisors.isInvertible_invertibleSheaf_picard E
  have p := DelPezzo.CubicPicard.pullbackClass_of_iso f H P iH inferInstance (Iso.refl _)
  constructor
  · have h : pointLineClass M + picardClass E = pointLineClass N := by
      rw [cm,cn,two_smul,← sub_sub,sub_add_cancel]
    exact (X.picardClass_eq_iff _ _ _ _).mp
      ((Stacks.SheafOfModules.picardClass_schemeTensor X M (divisorSheaf E) im ed).trans h)
  · have h : pointLineClass N + picardClass E = pointLineClass P := by
      rw [cn,sub_add_cancel]; exact p
    exact (X.picardClass_eq_iff _ _ _ _).mp
      ((Stacks.SheafOfModules.picardClass_schemeTensor X N (divisorSheaf E) iN ed).trans h)

theorem square_count (q : X ⟶ Spec (.of k)) (M : X.Modules)
    [im : Stacks.Ample.IsInvertibleModule X M]
    (d : sections q (pointLineClass M) = 7)
    (e : sections q ((2 : ℤ) • pointLineClass M) = 25) :
    Module.finrank k (globalSectionsOverField k q M) = 7 ∧
    Module.finrank k (globalSectionsOverField k q (M ⊗ M)) = 25 := by
  let N : X.Modules := M ⊗ M
  letI : Stacks.Ample.IsInvertibleModule X N :=
    Stacks.SheafOfModules.isInvertible_schemeTensor X M M im im
  have h : pointLineClass N = (2 : ℤ) • pointLineClass M := by
    rw [two_smul]
    exact Stacks.SheafOfModules.picardClass_schemeTensor X M M im im
  have m : (Module.finrank k (globalSectionsOverField k q M) : ℤ) = 7 :=
    (sections_global q M inferInstance).symm.trans d
  have z : (Module.finrank k (globalSectionsOverField k q N) : ℤ) = 25 :=
    (sections_global q N inferInstance).symm.trans ((congrArg (sections q) h).trans e)
  change _ ∧ Module.finrank k (globalSectionsOverField k q N) = 25
  omega


end FanoThreefolds.PanelE.GenusNineRecognition
