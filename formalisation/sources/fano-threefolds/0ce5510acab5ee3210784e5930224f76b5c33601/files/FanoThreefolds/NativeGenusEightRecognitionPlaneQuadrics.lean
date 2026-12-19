import FanoThreefolds.NativeGenusEightRecognitionTarget
import FanoThreefolds.NativeGenusBoundCubicRestriction

/-! The quadratic restriction and its products on the exceptional plane.
We use the degree-two twist throughout the section identifications, following
the degree-three argument of GenusBound.Point.cubic_restriction. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.Picard (schemePullbackClassHom)
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf picardClass)
open ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open FanoThreefolds.PanelB (polarizationProduct)

universe u
namespace FanoThreefolds.PanelE.GenusEightRecognition
open GenusBound GenusBound.Point GenusBound.Products GenusBound.Flag

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
attribute [local instance] recognitionDivisorInvertible PanelG.RegularCut.cutBaseInvertible
@[instance_reducible] noncomputable local instance quadricTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Y Z : Scheme.{u}}

private noncomputable def asForms (k : Type u) [Field k] (n : ℕ) :
    PlaneForms k n ≃ₗ[k] globalSectionsOverField k (projToSpecCoeff k 2)
      (twistingSheaf (polyGrading k 2) (n : ℤ)) :=
  LinearEquiv.ofBijective (LowGenus.formSection k 2 n)
    (Stacks.ProjectiveSpace.Cohomology.bijective_degreeSection_mvPolynomial k 2 n)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
private theorem plane_forms_mul (x y : PlaneForms k 2) :
    let P := AlgebraicGeometry.Proj (polyGrading k 2)
    let T : P.Modules := twistingSheaf (polyGrading k 2) 2
    let m : T ⊗ T ⟶ twistingSheaf (polyGrading k 2) 4 :=
      Stacks.AlgebraicGeometry.ProjInvertibleLocus.twistMultiplicationMap (polyGrading k 2) 2 2
    m.app ⊤ (polarizationProduct T (asForms k 2 x) (asForms k 2 y)) =
      asForms k 4 ⟨x.val * y.val,MvPolynomial.IsHomogeneous.mul
        (show MvPolynomial.IsHomogeneous x.val 2 from x.property)
        (show MvPolynomial.IsHomogeneous y.val 2 from y.property)⟩ :=
  Stacks.AlgebraicGeometry.TwistDataFromChart.absoluteTwistProduct_degreeSection
    (polyGrading k 2) 2 2 x y

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
private theorem plane_forms (q : AlgebraicGeometry.Proj (polyGrading k 2) ⟶ Spec (.of k))
    (hq : q = projToSpecCoeff k 2) :
    let P := AlgebraicGeometry.Proj (polyGrading k 2)
    let T : P.Modules := twistingSheaf (polyGrading k 2) 2
    ∃ R : globalSectionsOverField k q T ≃ₗ[k] PlaneForms k 2,
    ∃ S : globalSectionsOverField k q (T ⊗ T) →ₗ[k] MvPolynomial (Fin 3) k,
      ∀ x y : globalSectionsOverField k q T,
        S (polarizationProduct T x y) = (R x).val * (R y).val := by
  subst q
  intro P T
  let m : T ⊗ T ⟶ twistingSheaf (polyGrading k 2) 4 :=
    Stacks.AlgebraicGeometry.ProjInvertibleLocus.twistMultiplicationMap (polyGrading k 2) 2 2
  let t := (globalSectionsOverFieldMap k (projToSpecCoeff k 2) m).hom
  let S := (PlaneForms k 4).subtype.comp ((asForms k 4).symm.toLinearMap.comp t)
  refine ⟨(asForms k 2).symm,S,?_⟩
  intro x y
  obtain ⟨a,rfl⟩ := (asForms k 2).surjective x
  obtain ⟨b,rfl⟩ := (asForms k 2).surjective y
  refine Eq.trans (b := a.val * b.val) ?_
    (congrArg₂ (fun u v : PlaneForms k 2 => u.val * v.val)
      ((asForms k 2).symm_apply_apply a) ((asForms k 2).symm_apply_apply b)).symm
  let z : PlaneForms k 4 := ⟨a.val * b.val,MvPolynomial.IsHomogeneous.mul
    (show MvPolynomial.IsHomogeneous a.val 2 from a.property)
    (show MvPolynomial.IsHomogeneous b.val 2 from b.property)⟩
  have h : t (polarizationProduct T (asForms k 2 a) (asForms k 2 b)) = asForms k 4 z :=
    plane_forms_mul a b
  exact congrArg Subtype.val ((congrArg (asForms k 4).symm h).trans
    ((asForms k 4).symm_apply_apply z))

set_option maxHeartbeats 500000 in
private theorem product_on_subscheme (s : X ⟶ Spec (.of k)) (M : X.Modules)
    [Stacks.Ample.IsInvertibleModule X M] (j : Z ⟶ X) (T : Z.Modules)
    (e : (Scheme.Modules.pullback j).obj M ≅ T) :
    ∃ r : globalSectionsOverField k s M →ₗ[k] globalSectionsOverField k (j ≫ s) T,
    ∃ t : globalSectionsOverField k s (M ⊗ M) →ₗ[k] globalSectionsOverField k (j ≫ s) (T ⊗ T),
      (∀ x, r x = 0 ↔ recognitionRestriction s M j x = 0) ∧
      ∀ x y, t (productMap s M x y) = polarizationProduct T (r x) (r y) := by
  let c := Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso j M M
  let u := (globalSectionsOverFieldMap k (j ≫ s) e.hom).hom
  let r := u.comp (recognitionRestriction s M j)
  let t := (globalSectionsOverFieldMap k (j ≫ s) (c ≪≫ (e ⊗ᵢ e)).hom).hom.comp
    (recognitionRestriction s (M ⊗ M) j)
  refine ⟨r,t,?_,?_⟩
  · have inj : Function.Injective u := fun _ _ h => Scheme.Modules.hom_app_injective e (op ⊤) h
    intro x
    exact ⟨fun h => inj (h.trans (map_zero u).symm),
      fun h => (congrArg u h).trans (map_zero u)⟩
  · intro x y
    rw [productMap_apply]
    have hc : c.hom.app ⊤ (pullbackSectionTop j (M ⊗ M) (polarizationProduct M x y)) =
        polarizationProduct ((Scheme.Modules.pullback j).obj M)
          (pullbackSectionTop j M x) (pullbackSectionTop j M y) :=
      PanelB.polarizationProduct_pullbackSectionTop j M x y
    exact (congrArg ((e ⊗ᵢ e).hom.app ⊤) hc).trans
      (Stacks.SheafOfModules.tensorSections_tensorMapAt Z.sheaf.obj Z.ringCatSheaf.property
        (op ⊤) _ T _ T e.hom e.hom (pullbackSectionTop j M x) (pullbackSectionTop j M y))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem quadric_product_map (s : X ⟶ Spec (.of k)) (M : X.Modules)
    [Stacks.Ample.IsInvertibleModule X M] (j : AlgebraicGeometry.Proj (polyGrading k 2) ⟶ X)
    (hj : j ≫ s = projToSpecCoeff k 2)
    (e : (Scheme.Modules.pullback j).obj M ≅ twistingSheaf (polyGrading k 2) 2) :
    ∃ R : globalSectionsOverField k s M →ₗ[k] PlaneForms k 2,
    ∃ S : globalSectionsOverField k s (M ⊗ M) →ₗ[k] MvPolynomial (Fin 3) k,
      (∀ x, R x = 0 ↔ recognitionRestriction s M j x = 0) ∧
      ∀ x y, S (productMap s M x y) = (R x).val * (R y).val := by
  obtain ⟨r,t,ker,mul⟩ := product_on_subscheme s M j _ e
  obtain ⟨A,B,prod⟩ := plane_forms (j ≫ s) hj
  refine ⟨A.toLinearMap.comp r,B.comp t,?_,?_⟩
  · intro x
    exact (A.map_eq_zero_iff).trans (ker x)
  · intro x y
    exact (congrArg B (mul x y)).trans (prod (r x) (r y))

set_option maxHeartbeats 450000 in
private theorem quadric_onto (s : X ⟶ Spec (.of k)) [IsProper s]
    (j : Z ⟶ X) (D : X.IdealSheafData) [IsEffectiveCartierDivisor D] (jd : j.ker = D)
    (a : X.picardGroup) (cost : sections s (a - picardClass D) + 6 ≤ sections s a)
    (R : globalSectionsOverField k s (picardRep a) →ₗ[k] PlaneForms k 2)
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
  letI : Module.Finite k (PlaneForms k 2) :=
    Module.Finite.of_fg (MvPolynomial.homogeneousSubmodule_fg (Fin 3) k 2)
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
  have dim : Module.finrank k (PlaneForms k 2) = 6 := by
    rw [PlaneForms,MvPolynomial.finrank_homogeneousSubmodule,Fintype.card_fin]; decide
  have rk : Module.finrank k (LinearMap.range R) + Module.finrank k (LinearMap.ker R) =
      Module.finrank k (globalSectionsOverField k s M) := R.finrank_range_add_finrank_ker
  apply LinearMap.range_eq_top.mp
  exact Submodule.eq_top_of_finrank_eq (le_antisymm (LinearMap.range R).finrank_le (by omega))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 650000 in
theorem quadric_restriction [IsLocallyNoetherian Y]
    (s : Y ⟶ Spec (.of k)) [IsProper s] [Smooth s] [SmoothOfRelativeDimension 3 s]
    (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p] (hp : p ≫ s = 𝟙 _)
    (h : Y.picardGroup)
    (cost : sections (blowUpToBase p.ker ≫ s) (markedClass p h 1 3) + 6 ≤
      sections (blowUpToBase p.ker ≫ s) (markedClass p h 1 2)) :
    let q := blowUpToBase p.ker ≫ s
    let M := picardRep (markedClass p h 1 2)
    ∃ R : globalSectionsOverField k q M →ₗ[k] PlaneForms k 2,
    ∃ S : globalSectionsOverField k q (M ⊗ M) →ₗ[k] MvPolynomial (Fin 3) k,
      Function.Surjective R ∧
      ∀ x y, S (productMap q M x y) = (R x).val * (R y).val := by
  let f := blowUpToBase p.ker
  let q := f ≫ s
  let D := exceptionalIdeal p.ker
  let E := picardClass D
  let B := schemePullbackClassHom f h
  let a := markedClass p h 1 2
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
  let T : P.Modules := twistingSheaf (polyGrading k 2) 2
  let N := (Scheme.Modules.pullback j).obj M
  letI inN : Stacks.Ample.IsInvertibleModule P N := isInvertible_pullbackObj j M
  have base : r (pointLineClass M) = pointLineClass N :=
    DelPezzo.CubicPicard.pullbackClass_of_iso j M N im inN (Iso.refl _)
  have cls : pointLineClass M = a := picardClass_picardRep a
  have pull : pointLineClass N = planeTwistClass k 2 := by
    rw [← base,cls]
    change r ((1 : ℤ) • B - (2 : ℤ) • E) = _
    rw [one_smul,map_sub,map_zsmul,rb,re,smul_neg,zero_sub,neg_neg]
    exact plane_twist_multiple k 2
  obtain ⟨e⟩ := (P.picardClass_eq_iff N T inN (planeTwistInv k 2)).mp pull
  obtain ⟨R,S,van,prod⟩ := quadric_product_map q M j face e
  refine ⟨R,S,quadric_onto q j D ker a ?_ R van,prod⟩
  have diff : a - picardClass D = markedClass p h 1 3 := by
    change (1 : ℤ) • B - (2 : ℤ) • E - E = (1 : ℤ) • B - (3 : ℤ) • E
    have scale : (3 : ℤ) • E = (2 : ℤ) • E + E := by
      rw [show (3 : ℤ) = 2+1 by decide,add_smul,one_smul]
    rw [sub_sub,scale]
  rw [diff]
  exact cost


end FanoThreefolds.PanelE.GenusEightRecognition
