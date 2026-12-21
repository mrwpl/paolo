import FanoThreefolds.PanelEPointCurveProductDatumBase
import FanoThreefolds.PanelEPointFiniteBase
import MMP.AlgebraicGeometry.Divisor.DivisorialSheafIso
import MMP.AlgebraicGeometry.Intersection.CurveDegreeProjection
import StacksFrontier.AlgebraicGeometry.ProjBaseChange.IsIso
import MMP.AlgebraicGeometry.Singularities.Bertini.GeneralMemberSNC
import FanoThreefolds.PanelEResidualProductGeometry
import StacksFrontier.AlgebraicGeometry.Properties.AmpleExternalTensorProduct
import MMP.AlgebraicGeometry.Divisor.DivisorialSheafTensor

section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MMP.Mori
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.AlgebraicGeometry.ProjBaseChange (polynomialComparison)

universe u

namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Projectivity and the dimension for the indicated polynomial-line product. -/
theorem productDatum_projective_dim {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [pr : AlgebraicGeometry.IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3) :
    let p := projToSpecCoeff k 1
    AlgebraicGeometry.IsProjectiveVariety k (pullback.fst s p ≫ s) ∧
      topologicalKrullDim ↥(pullback s p : Scheme.{u}) = 4 := by
  intro p
  letI productSmooth : AlgebraicGeometry.IsSmoothVariety k (pullback.fst s p ≫ s) := productDatum_smoothVariety s
  letI : IsProper p := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 1
  letI : IsIntegral (Proj (polyGrading k 1)) := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 1
  letI : AlgebraicGeometry.IsVariety k p := {}
  let e := (polynomialComparison k 1).iso
  have base : e.hom ≫ p = (projectiveSpaceOver 1 (Spec (.of k)) ↘ Spec (.of k)) :=
    (polynomialComparison k 1).toBase
  have hp : IsProjectiveMorphism p :=
    ⟨1,e.inv,inferInstance,by rw [← base,e.inv_hom_id_assoc]⟩
  have hf : IsProjectiveMorphism (pullback.fst s p) := by
    obtain ⟨m,j,hj,fac⟩ := hp.baseChange s
    letI := hj
    refine ⟨m,(pullbackSymmetry s p).hom ≫ j,inferInstance,?_⟩
    rw [Category.assoc,fac,pullbackSymmetry_hom_comp_snd]
  refine ⟨(AlgebraicGeometry.isProjectiveVariety_iff k _).2 ⟨productSmooth.toIsVariety,hf.comp pr.isProjective⟩,?_⟩
  have pdim : topologicalKrullDim ↥(AlgebraicGeometry.Proj (polyGrading k 1)) = 1 :=
    (Stacks.ProjectiveSpace.topologicalKrullDim_proj k (Fin 2)).trans (by norm_num)
  rw [AlgebraicGeometry.topologicalKrullDim_pullback_of_isVariety k s p, dim, pdim] <;> norm_num

/-- Pullback of an ample line has nonnegative degree on each proper integral
curve even for a projection with positive-dimensional fibres. -/
theorem productDatum_nef_from_pullback {k : Type u} [Field k] {X Y : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsVariety k s] (f : Y ⟶ X)
    [IsLocallyNoetherian Y] [IsNormal Y] [QuasiCompact (f ≫ s)]
    (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A] (ample : Scheme.Modules.IsAmple X A)
    (D : Divisor Y) (cart : D.IsCartier)
    (e : D.divisorialSheaf ≅ (Scheme.Modules.pullback f).obj A) : D.IsNef k (f ≫ s) := by
  letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace (f ≫ s)
  letI := cart.isInvertibleModule_divisorialSheaf
  letI := isInvertible_pullbackObj f A
  refine ⟨cart,fun C i _ integral proper dc => ?_⟩
  let t := i ≫ f
  letI cp : IsProper (t ≫ s) :=
    (congrArg (fun a : C ⟶ Spec (.of k) => IsProper a) (Category.assoc i f s)).mpr proper
  letI : UniversallyClosed (t ≫ s) := cp.toUniversallyClosed
  let cVariety : AlgebraicGeometry.IsVariety k (t ≫ s) :=
    { toIsIntegral := integral
      toIsSeparated := cp.toIsSeparated
      toLocallyOfFiniteType := cp.toLocallyOfFiniteType
      toQuasiCompact := inferInstance }
  letI : AlgebraicGeometry.IsCurve k (t ≫ s) :=
    { toIsVariety := cVariety, topologicalKrullDim_eq_one := dc }
  have cmp : D.degreeOn k (f ≫ s) i dc.le cart = degreeOn k s t dc.le A := by
    rw [← degreeOn_pullback_eq_degreeOn_comp (f ≫ s) s f i rfl]
    exact degreeOn_eq_of_iso k (f ≫ s) i dc.le e
  rw [cmp]
  by_cases constant : ∃ x : X, Set.range t = {x}
  · exact (degreeOn_eq_zero_of_range_eq_singleton s t A constant).ge
  · rw [degreeOn_eq_degreeOver_mul s t A constant]
    letI : IsProper t := IsProper.of_comp t s
    letI : IsProper (t.imageι ≫ s) := isProper_imageι_comp t s
    letI : AlgebraicGeometry.IsCurve k (t.imageι ≫ s) := isCurve_imageι_comp s t constant
    letI := isInvertible_pullbackObj t.imageι A
    exact mul_nonneg (by positivity) (invertibleCurveDegree_pos_of_isAmple_of_isCurve k (t.imageι ≫ s)
      (topologicalKrullDim_image_le_one s t) _ (isAmple_pullback_of_isFinite t.imageι A ample)).le

/-- The class of a sheaf identified with a tensor product of two pullbacks. -/
theorem productDatum_class_of_pullback_tensor {S X Y : Scheme.{u}} (f : S ⟶ X) (g : S ⟶ Y)
    (A : X.Modules) (B : Y.Modules) (M : S.Modules)
    [iA : Stacks.Ample.IsInvertibleModule X A] [iB : Stacks.Ample.IsInvertibleModule Y B]
    [iM : Stacks.Ample.IsInvertibleModule S M]
    (e : M ≅ Stacks.SheafOfModules.schemeTensor S
      ((Scheme.Modules.pullback f).obj A) ((Scheme.Modules.pullback g).obj B)) :
    pointLineClass M = Stacks.SheafOfModules.pullbackPicardHom f (pointLineClass A) +
      Stacks.SheafOfModules.pullbackPicardHom g (pointLineClass B) := by
  let L := (Scheme.Modules.pullback f).obj A
  let N := (Scheme.Modules.pullback g).obj B
  let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 iA
  let b := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ B).2 iB
  let l := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).2 (isInvertible_pullbackObj f A)
  let n := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ N).2 (isInvertible_pullbackObj g B)
  let m := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ M).2 iM
  let tensor := Stacks.SheafOfModules.isInvertible_schemeTensor S L N l n
  exact ((S.picardClass_eq_iff M _ m tensor).2 ⟨e⟩).trans
    ((Stacks.SheafOfModules.picardClass_schemeTensor S L N l n).trans
      (congrArg₂ (· + ·) (Stacks.SheafOfModules.pullbackPicardHom_picardClass f A a).symm
        (Stacks.SheafOfModules.pullbackPicardHom_picardClass g B b).symm))

/-- Identify the ordinary Weil representative of the canonical bundle with
the actual relative top forms on the whole smooth scheme. -/
theorem productDatum_canonicalLine {k : Type u} [Field k] {Y : Scheme.{u}}
    [IsLocallyNoetherian Y] [IsNormal Y] (s : Y ⟶ Spec (.of k)) [Smooth s]
    {K : Divisor Y} {n : ℕ} (can : K.IsCanonicalDivisor s n) :
    Nonempty (K.divisorialSheaf ≅ Scheme.Hom.relativeDifferentialForms s n) := by
  have sm : IsSmoothScheme s := isSmoothScheme_of_smooth inferInstance
  have tri : (smoothLocus s).ι ≫ s = ((smoothLocus s).ι ≫ s) ≫ 𝟙 _ := (Category.comp_id _).symm
  letI := Scheme.Hom.isIso_relativeDifferentialFormsMap_of_etale (smoothLocus s).ι s _ (𝟙 _) tri n
  exact MMP.Flips.nonempty_iso_of_restrict_iso sm (can.iso ≪≫
    (asIso (Scheme.Hom.relativeDifferentialFormsMap (smoothLocus s).ι s _ (𝟙 _) tri n)).symm ≪≫
    ((Scheme.Modules.restrictFunctorIsoPullback (smoothLocus s).ι).app _).symm)

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace MMP.Mori Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)

universe u
noncomputable section
namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The support of the divisor of a section is the support of its scheme of zeros. -/
theorem productDatum_member_support {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsNormal Y] [CompactSpace Y] (D : Divisor Y) (cart : D.IsCartier)
    [Stacks.Ample.IsInvertibleModule Y D.divisorialSheaf]
    (a : D.divisorialSubmodule ⊤) (nz : a ≠ 0) :
    (D.zeroDivisor a nz).supp = (zeroScheme Y D.divisorialSheaf a).support := by
  classical
  apply SetLike.ext
  intro y
  constructor
  · intro hit
    obtain ⟨E, coeff, member⟩ := DivisorWithCoeffs.mem_supp_iff.mp hit
    have atPrime : E.genericPoint ∈ (zeroScheme Y D.divisorialSheaf a).support := by
      by_contra outside
      exact coeff (coeff_zeroDivisor_eq_zero_of_notMem D cart a nz E outside)
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at member
    exact (specializes_iff_mem_closure.mpr member).mem_closed
      (zeroScheme Y D.divisorialSheaf a).support.isClosed atPrime
  · intro hit
    by_contra outside
    exact ((mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme D.divisorialSheaf a y).1
      (mem_nonvanishingOpen_of_notMem_supp D cart a nz y outside)) hit

/-- The MMP linear system and the complete evaluation ideal have the same
closed base set, with the zero section accounted for in the latter. -/
theorem productDatum_divisorial_base {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsNormal Y] [CompactSpace Y] (D : Divisor Y) (cart : D.IsCartier)
    [Stacks.Ample.IsInvertibleModule Y D.divisorialSheaf] :
    D.baseLocus = (fixedCompleteBaseIdeal D.divisorialSheaf).support := by
  classical
  apply SetLike.ext
  intro y
  change y ∈ (D.baseLocus : Set Y) ↔ _
  rw [Divisor.mem_baseLocus_iff]
  simp only [fixedCompleteBaseIdeal, Scheme.IdealSheafData.support_iSup, Closeds.mem_iInf]
  constructor
  · intro h a
    by_cases nz : a = 0
    · rw [nz, AlgebraicGeometry.zeroScheme_zero, Scheme.IdealSheafData.support_bot]
      trivial
    · exact (productDatum_member_support D cart a nz) ▸ h a nz
  · intro h a nz
    rw [productDatum_member_support D cart a nz]
    exact h a

/-- A nonzero original section supplies a nonzero section of every chosen
divisorial representative of the line on the polynomial projective-line product. -/
theorem productDatum_live_section {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (a : Γ(A,⊤)) (nz : a ≠ 0) :
    let f := pullback.fst s (projToSpecCoeff k 1)
    ∀ (L : (pullback s (projToSpecCoeff k 1)).Modules) (e : L ≅ (Scheme.Modules.pullback f).obj A),
      ∃ t : Γ(L,⊤), t ≠ 0 := by
  intro f L e
  let b := pullbackGlobalSections f A a
  have bn : b ≠ 0 := by
    intro h
    apply nz
    apply (residualProduct_sections_bijective s A).injective
    exact h.trans ((pullbackGlobalSections_eq_pullbackSectionTop f A 0).trans
      (pullbackSectionTop_zero f A)).symm
  refine ⟨e.inv.val.app (op ⊤) b, ?_⟩
  intro h
  apply bn
  have eq : e.hom.val.app (op ⊤) (e.inv.val.app (op ⊤) b) = b :=
    congrArg (fun m : (Scheme.Modules.pullback f).obj A ⟶ _ => m.val.app (op ⊤) b)
      e.inv_hom_id
  exact eq.symm.trans ((congrArg (fun w => e.hom.val.app (op ⊤) w) h).trans
    (e.hom.val.app (op ⊤)).hom.map_zero)

end FanoThreefolds.PanelE

end
end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.SheafOfModules (pullbackPicardHom pullbackPicardHom_picardClass)

universe u
namespace FanoThreefolds.PanelE

noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

@[instance_reducible] private local instance datumAdjointTensor (S : Scheme.{u}) :
    MonoidalCategory S.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal S.sheaf.obj S.ringCatSheaf.property

private theorem datumProduct_sum {S : Scheme.{u}} (L M N : S.Modules)
    [Stacks.Ample.IsInvertibleModule S L] [Stacks.Ample.IsInvertibleModule S M]
    [Stacks.Ample.IsInvertibleModule S N] (iso : L ⊗ M ≅ N) :
    pointLineClass L + pointLineClass M = pointLineClass N :=
  (Stacks.SheafOfModules.picardClass_schemeTensor S L M _ _).symm.trans
    ((S.picardClass_eq_iff _ _ _ _).2 ⟨iso⟩)

private theorem datumProduct_inverse {S : Scheme.{u}} (L M : S.Modules)
    [Stacks.Ample.IsInvertibleModule S L] [Stacks.Ample.IsInvertibleModule S M]
    (iso : L ⊗ M ≅ SheafOfModules.unit S.ringCatSheaf) :
    pointLineClass L + pointLineClass M = 0 :=
  (Stacks.SheafOfModules.picardClass_schemeTensor S L M _ _).symm.trans
    ((S.picardClass_eq_zero_iff _ _).2 ⟨iso⟩)

private theorem datumProduct_cancel {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup Z] (f : X →+ Z) (g : Y →+ Z) {a w : X} {b t : Y} {e m : Z}
    (he : e = f a + g b) (hm : m = f w + g t) (hx : a + w = 0) (hy : b + t = 0) :
    e + m = 0 := by
  calc
    e + m = (f a + f w) + (g b + g t) := by rw [he, hm]; abel
    _ = f (a + w) + g (b + t) := congrArg₂ (· + ·) (f.map_add a w).symm (g.map_add b t).symm
    _ = 0 := by rw [hx, hy, map_zero, map_zero, add_zero]

set_option maxHeartbeats 600000 in
/-- The external product of the actual anticanonical sheaf and O(2) is
ample. Its class is inverse to the class of the fourth differentials of
the product, expressed using any isomorphic invertible sheaf M. -/
theorem productDatum_ample_inverse {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [v : IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3) :
    let A := sheafDual (canonicalBundle s)
    letI := PanelG.threefoldAnticanonicalInvertible s dim
    let p := projToSpecCoeff k 1
    let W := pullback s p
    let f := pullback.fst s p
    Scheme.Modules.IsAmple X A →
    ∀ (M : W.Modules) [Stacks.Ample.IsInvertibleModule W M],
      (M ≅ Scheme.Hom.relativeDifferentialForms (f ≫ s) 4) →
      ∃ (E : W.Modules) (inv : Stacks.Ample.IsInvertibleModule W E),
        letI := inv
        Scheme.Modules.IsAmple W E ∧ pointLineClass E + pointLineClass M = 0 := by
  let w := canonicalBundle s
  let A := sheafDual w
  let p := projToSpecCoeff k 1
  let G := polyGrading k 1
  let P := AlgebraicGeometry.Proj G
  let W := pullback s p
  let f := pullback.fst s p
  let g := pullback.snd s p
  let T : ℤ → P.Modules := twistingSheaf G
  letI : SmoothOfRelativeDimension 3 s :=
    MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 dim
  letI : Stacks.Ample.IsInvertibleModule X w :=
    Stacks.Discriminant.isInvertible_relativeDifferentialForms s 3
  letI : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
  letI : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 w :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ w).2 inferInstance
  refine fun ample => ?_
  intro M invM isoM
  let cover := Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 1
  letI (a : ℤ) : Stacks.Ample.IsInvertibleModule P (T a) :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf G cover a
  let E := Stacks.AmpleExternalTensor.externalTensor s p A (T 2)
  letI : Stacks.Ample.IsInvertibleModule W E :=
    Stacks.AmpleExternalTensor.isInvertibleModule_externalTensor s p A (T 2)
  obtain ⟨pow⟩ := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.nonempty_tensorPowModule_iso_twistingSheaf
    G cover 2
  letI := Stacks.Ample.isInvertibleModule_tensorPowModule P (T 1) 2
  have hp := Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple (X := P) (T 1) 2
    (by decide) (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k 1)
  have ample2 : Scheme.Modules.IsAmple P (T 2) :=
    Scheme.Modules.isAmple_of_iso pow ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple P _).2 hp)
  have hE := Stacks.AmpleExternalTensor.isAmple_externalTensor_of_isAffine s p A (T 2)
    ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X A).1 ample)
    ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple P (T 2)).1 ample2)
  refine ⟨E,inferInstance,(Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple W E).2 hE,?_⟩
  let eval : A ⊗ w ≅ SheafOfModules.unit X.ringCatSheaf :=
    @asIso _ _ _ _ (Stacks.SheafOfModules.evaluation X.presheaf X.ringCatSheaf.2 w)
      (Stacks.SheafOfModules.Invertible.isIso_evaluation X.presheaf X.ringCatSheaf.2 w)
  let unitT : T 2 ⊗ T (-2) ≅ SheafOfModules.unit P.ringCatSheaf :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.twistMultiplicationIso G cover 2 (-2) ≪≫
      eqToIso (congrArg T (show (2 : ℤ) + (-2) = 0 by decide)) ≪≫
      Stacks.AlgebraicGeometry.ProjEulerSequence.twistingSheafZeroIsoUnit G
  have clsE : pointLineClass E = pullbackPicardHom f (pointLineClass A) +
      pullbackPicardHom g (pointLineClass (T 2)) :=
    productDatum_class_of_pullback_tensor f g A (T 2) E (Iso.refl E)
  obtain ⟨canonical⟩ := residualProduct_canonical s dim
  have clsM : pointLineClass M = pullbackPicardHom f (pointLineClass w) +
      pullbackPicardHom g (pointLineClass (T (-2))) :=
    productDatum_class_of_pullback_tensor f g w (T (-2)) M (isoM ≪≫ canonical)
  exact datumProduct_cancel (pullbackPicardHom f) (pullbackPicardHom g) clsE clsM
    (datumProduct_inverse A w eval) (datumProduct_inverse (T 2) (T (-2)) unitT)

/-- The ample adjoint difference for the actual Weil representatives, with
a=1. Its positivity follows from the product canonical bundle and nefness
of the pullback of the original ample bundle. -/
theorem productDatum_gap {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [pr : IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3) :
    let A := sheafDual (canonicalBundle s)
    letI := PanelG.threefoldAnticanonicalInvertible s dim
    let p := projToSpecCoeff k 1
    let W := pullback s p
    let f := pullback.fst s p
    letI productSmooth : AlgebraicGeometry.IsSmoothVariety k (f ≫ s) := productDatum_smoothVariety s
    letI : IsLocallyNoetherian W :=
      @LocallyOfFiniteType.isLocallyNoetherian _ _ (f ≫ s) productSmooth.toLocallyOfFiniteType
        (isLocallyNoetherian_Spec.mpr inferInstance)
    letI : CompactSpace W :=
      @QuasiCompact.compactSpace_of_compactSpace _ _ (f ≫ s) productSmooth.toQuasiCompact PrimeSpectrum.compactSpace
    letI : IsNormal W := @isNormal_of_smooth_over_field k _ W (f ≫ s) productSmooth.toSmooth
    Scheme.Modules.IsAmple X A →
    ∀ (D K : MMP.Mori.Divisor W) (cartD : D.IsCartier),
      (D.divisorialSheaf ≅ (Scheme.Modules.pullback f).obj A) →
      K.IsCanonicalDivisor (f ≫ s) 4 →
      ∃ cart : (D-K).IsCartier, (D-K).IsAmple cart := by
  let p := projToSpecCoeff k 1
  let f := pullback.fst s p
  let W := pullback s p
  let A := sheafDual (canonicalBundle s)
  letI productSmooth : AlgebraicGeometry.IsSmoothVariety k (f ≫ s) := productDatum_smoothVariety s
  letI : AlgebraicGeometry.IsProjectiveVariety k (f ≫ s) := (productDatum_projective_dim s dim).1
  letI : IsLocallyNoetherian W :=
    @LocallyOfFiniteType.isLocallyNoetherian _ _ (f ≫ s) productSmooth.toLocallyOfFiniteType
      (isLocallyNoetherian_Spec.mpr inferInstance)
  letI : CompactSpace W :=
    @QuasiCompact.compactSpace_of_compactSpace _ _ (f ≫ s) productSmooth.toQuasiCompact PrimeSpectrum.compactSpace
  letI : IsNormal W := @isNormal_of_smooth_over_field k _ W (f ≫ s) productSmooth.toSmooth
  letI : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
  refine fun amp D K hD e hK => ?_
  have allcart := (MMP.Mori.Divisor.cartier_weil_dictionary_of_isSmoothVariety k (f ≫ s)).1
  have kc := allcart K
  have gc := allcart (D-K)
  letI := kc.isInvertibleModule_divisorialSheaf
  letI := gc.isInvertibleModule_divisorialSheaf
  letI := hD.isInvertibleModule_divisorialSheaf
  obtain ⟨E,inv,ample,inverse⟩ := productDatum_ample_inverse s dim amp K.divisorialSheaf
    (productDatum_canonicalLine (f ≫ s) hK).some
  letI := inv
  have nef := productDatum_nef_from_pullback s f A amp D hD e
  let tensor : (D-K).divisorialSheaf ⊗ K.divisorialSheaf ≅ D.divisorialSheaf :=
    gc.divisorialSheafTensorIso kc ≪≫
      eqToIso (congrArg MMP.Mori.Divisor.divisorialSheaf (sub_add_cancel D K))
  have lv := eq_sub_of_add_eq (datumProduct_sum _ _ _ tensor)
  have ev := (eq_sub_of_add_eq inverse).trans (zero_sub _)
  apply Exists.intro gc
  apply (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple W _).1
  apply pointAmpleNef (f ≫ s) E D.divisorialSheaf (D-K).divisorialSheaf ample
    ((MMP.Mori.Divisor.isNef_iff k (f ≫ s) D hD).1 nef)
  change pointLineClass (D-K).divisorialSheaf = pointLineClass E + pointLineClass D.divisorialSheaf
  rw [lv,ev]; abel

end
end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.SheafOfModules (pullbackPicardHom pullbackPicardHom_picardClass)

universe u
noncomputable section
namespace FanoThreefolds.PanelE

attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

@[instance_reducible] private local instance productDatumClassTensor (Y : Scheme.{u}) :
    MonoidalCategory Y.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal Y.sheaf.obj Y.ringCatSheaf.property

private theorem datumProduct_canonical_coordinates {X Y Z : Type*} [AddCommGroup X]
    [AddCommGroup Y] [AddCommGroup Z] (f : X →+ Z) (g : Y →+ Z)
    {a w : X} {b t : Y} {m : Z} (hm : m = f w + g t)
    (hx : a + w = 0) (ht : t = (-2 : ℤ) • b) :
    m = -f a - (2 : ℤ) • g b := by
  have hw : w = -a := by
    calc
      w = (a + w) - a := by abel
      _ = -a := by rw [hx, zero_sub]
  rw [hm, hw, ht, map_neg, map_zsmul]
  abel

set_option maxHeartbeats 600000 in
/-- Both Picard coordinates of an actual canonical divisor on the product.
The second coordinate is expressed in the positive polynomial hyperplane class. -/
theorem productDatum_canonicalPicardClass {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3) :
    let A := sheafDual (canonicalBundle s)
    letI := PanelG.threefoldAnticanonicalInvertible s dim
    let p := projToSpecCoeff k 1
    let W := pullback s p
    let f := pullback.fst s p
    let g := pullback.snd s p
    let O1 := twistingSheaf (polyGrading k 1) 1
    letI : Stacks.Ample.IsInvertibleModule (Proj (polyGrading k 1)) O1 :=
      Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf _
        (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 1) 1
    letI productSmooth : AlgebraicGeometry.IsSmoothVariety k (f ≫ s) := productDatum_smoothVariety s
    letI : IsLocallyNoetherian W :=
      @LocallyOfFiniteType.isLocallyNoetherian _ _ (f ≫ s) productSmooth.toLocallyOfFiniteType
        (isLocallyNoetherian_Spec.mpr inferInstance)
    letI : IsNormal W := @isNormal_of_smooth_over_field k _ W (f ≫ s) productSmooth.toSmooth
    ∀ (K : MMP.Mori.Divisor W) [Stacks.Ample.IsInvertibleModule W K.divisorialSheaf],
      K.IsCanonicalDivisor (f ≫ s) 4 →
      pointLineClass K.divisorialSheaf = -pullbackPicardHom f (pointLineClass A) -
        (2 : ℤ) • pullbackPicardHom g (pointLineClass O1) := by
  let w := canonicalBundle s
  let A := sheafDual w
  let p := projToSpecCoeff k 1
  let W := pullback s p
  let f := pullback.fst s p
  let g := pullback.snd s p
  let G := polyGrading k 1
  let P := AlgebraicGeometry.Proj G
  let T : ℤ → P.Modules := twistingSheaf G
  let cover := Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 1
  letI (n : ℤ) : Stacks.Ample.IsInvertibleModule P (T n) :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf G cover n
  letI : SmoothOfRelativeDimension 3 s :=
    MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 dim
  letI : Stacks.Ample.IsInvertibleModule X w :=
    Stacks.Discriminant.isInvertible_relativeDifferentialForms s 3
  letI : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 w :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ w).2 inferInstance
  letI : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
  letI productSmooth : AlgebraicGeometry.IsSmoothVariety k (f ≫ s) := productDatum_smoothVariety s
  letI : IsLocallyNoetherian W :=
    @LocallyOfFiniteType.isLocallyNoetherian _ _ (f ≫ s) productSmooth.toLocallyOfFiniteType
      (isLocallyNoetherian_Spec.mpr inferInstance)
  letI : IsNormal W := @isNormal_of_smooth_over_field k _ W (f ≫ s) productSmooth.toSmooth
  refine fun K => ?_
  intro invK hK
  let eval : A ⊗ w ≅ SheafOfModules.unit X.ringCatSheaf :=
    @asIso _ _ _ _ (Stacks.SheafOfModules.evaluation X.presheaf X.ringCatSheaf.2 w)
      (Stacks.SheafOfModules.Invertible.isIso_evaluation X.presheaf X.ringCatSheaf.2 w)
  have inv : pointLineClass A + pointLineClass w = 0 :=
    (Stacks.SheafOfModules.picardClass_schemeTensor X A w _ _).symm.trans
      ((X.picardClass_eq_zero_iff _ _).2 ⟨eval⟩)
  obtain ⟨pow⟩ := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.nonempty_tensorPowModule_iso_twistingSheaf
    G cover (-2)
  letI := Stacks.Ample.isInvertibleModule_tensorPowModule P (T 1) (-2)
  have kt : pointLineClass (T (-2)) = (-2 : ℤ) • pointLineClass (T 1) :=
    ((P.picardClass_eq_iff _ _ _ _).2 ⟨pow.symm⟩).trans
      (PanelB.DegreeBound.amplePower_picardClass (T 1) (-2))
  letI : Smooth (f ≫ s) := productSmooth.toSmooth
  obtain ⟨e⟩ := productDatum_canonicalLine (f ≫ s) hK
  obtain ⟨forms⟩ := residualProduct_canonical s dim
  have cls : pointLineClass K.divisorialSheaf =
      pullbackPicardHom f (pointLineClass w) + pullbackPicardHom g (pointLineClass (T (-2))) :=
    productDatum_class_of_pullback_tensor f g w (T (-2)) K.divisorialSheaf (e ≪≫ forms)
  exact datumProduct_canonical_coordinates (pullbackPicardHom f) (pullbackPicardHom g) cls inv kt

end FanoThreefolds.PanelE

end
end

