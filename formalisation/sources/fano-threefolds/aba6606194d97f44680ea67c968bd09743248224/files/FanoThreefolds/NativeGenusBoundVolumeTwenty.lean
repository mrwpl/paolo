import FanoThreefolds.NativeGenusBoundChartProducts
import FanoThreefolds.NativeGenusBoundLineNet
import FanoThreefolds.NativeGenusBoundEmbedding

/-! The rank of a system of products on the original threefold.
For six generators the net obstruction and the conic flag are
incompatible with a target of dimension eighteen. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory Module
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.ProjectiveChart (subschemeChart)
open Stacks.Picard (schemePullbackClassHom)
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf picardClass)
open FanoThreefolds.PanelB.LinearSection (variableBasis)
open FanoThreefolds.PanelG.RegularCut (cutTwist)

universe u v w
namespace FanoThreefolds.PanelE.GenusBound
open LowGenus Flag Point Products GenericLine

attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] PanelG.RegularCut.cutTwistInvertible PanelG.RegularCut.cutBaseInvertible
@[instance_reducible] noncomputable local instance volumeTwentyTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {Y X : Scheme.{u}} {n : ℕ}
    (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3)
    {V : Type v} [AddCommGroup V] [Module k V] {W : Type w} [AddCommGroup W] [Module k W]

namespace Ratio

/-- Compatibility of a bilinear map with the two actual spaces of
sections, via injective linear maps in degrees one and two. -/
def Realized (μ : V →ₗ[k] V →ₗ[k] W) : Prop :=
  let H : Y.Modules := sheafDual (canonicalBundle s)
  letI := PanelG.threefoldAnticanonicalInvertible s dy
  ∃ R : V →ₗ[k] globalSectionsOverField k s H,
  ∃ T : W →ₗ[k] globalSectionsOverField k s (Scheme.Modules.tensorObj H H),
    Function.Injective R ∧ Function.Injective T ∧
    ∀ x y, T (μ x y) = productMap s H (R x) (R y)

theorem residual_realized (f : X ⟶ Y) [IsIso f.c]
    (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M]
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D]
    (e : M ⊗ divisorSheaf D ≅ (Scheme.Modules.pullback f).obj (sheafDual (canonicalBundle s))) :
    Realized s dy (productMap (f ≫ s) M) := by
  letI := PanelG.threefoldAnticanonicalInvertible s dy
  obtain ⟨R,T,iR,iT,_,prod⟩ := lift_products s f (sheafDual (canonicalBundle s)) M D e
  exact ⟨R,T,iR,iT,prod⟩

set_option maxHeartbeats 500000 in
/-- A normalized realization in an integral affine algebra. The chosen
basis and its distinguished element are arbitrary. -/
theorem product_coordinates {ι : Type*} (v : AtVolume s dy (2*(n : ℤ)+8)) (large : 5 ≤ n)
    (μ : V →ₗ[k] V →ₗ[k] W) (real : Realized s dy μ) (size : 5 ≤ finrank k V)
    (b : Basis ι k V) (i : ι) :
    ∃ A : Type u, ∃ c : CommRing A, letI := c; ∃ a : Algebra k A, letI := a;
      ∃ r : V →ₗ[k] A, ∃ T : W →ₗ[k] A, IsDomain A ∧
        Function.Injective r ∧ Function.Injective T ∧
        (∀ x y, T (μ x y) = r x * r y) ∧ r (b i) = 1 ∧
        3 ≤ ringKrullDim (Algebra.adjoin k (Set.range (fun l => r (b l)))) := by
  letI : IsIntegral Y := vy.toIsVariety.toIsIntegral
  letI : IsProper s := isProper_of_isProjectiveMorphism s vy.isProjective
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  obtain ⟨j,hj,comp⟩ := embedded_at_volume s dy n v
  letI := hj
  let a : Fin (n+7) := 0
  letI : Nonempty (subschemeChart j a) := ⟨⟨_,chart_contains_generic j a s comp⟩⟩
  letI := chartAlgebra j a
  let H : Y.Modules := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule Y H := PanelG.threefoldAnticanonicalInvertible s dy
  obtain ⟨e⟩ := comp.2.1
  obtain ⟨R,T,iR,iT,prod⟩ := real
  obtain ⟨f,inj,lin,big⟩ := section_dimension s dy v large j comp a e R iR size
    (b i) (b.ne_zero i) b
  let d := normalized j a (f (b i)).val
  have nz : d ≠ 0 :=
    (forms_apply j a (f (b i))).symm.trans_ne
      ((map_ne_zero_iff (forms j a) (forms_injective j a s comp)).mpr
        ((map_ne_zero_iff f inj).mpr (b.ne_zero i)))
  have agree (x y : V) : T (μ x y) =
      productMap s H (e.hom.app ⊤ (restrictForms j 1 (f x)))
        (e.hom.app ⊤ (restrictForms j 1 (f y))) :=
    (prod x y).trans (congrArg₂ (fun p q => productMap s H p q) (lin x).symm (lin y).symm)
  obtain ⟨S,iS,eq⟩ := normalized_products j a s comp.1 H e f (b i) nz μ T iT agree
  let A := Localization.Away d
  letI : IsDomain A := Localization.Away.isDomain nz
  exact ⟨A,inferInstance,inferInstance,ratios j a f (b i),S,inferInstance,
    ratios_injective j a s comp f inj (b i) (b.ne_zero i),iS,eq,ratios_self j a f (b i),big⟩

/-- The first strict improvement on the four-product inequality. -/
theorem six_bound [FiniteDimensional k V] [FiniteDimensional k W]
    (v : AtVolume s dy (2*(n : ℤ)+8)) (large : 5 ≤ n)
    (μ : V →ₗ[k] V →ₗ[k] W) (prim : ProductIdentity μ)
    (real : Realized s dy μ) (six : finrank k V = 6) : 19 ≤ finrank k W := by
  letI : Module.Finite k (polyGrading k 5 1) := Module.Finite.of_basis (variableBasis k 5)
  let e : polyGrading k 5 1 ≃ₗ[k] V :=
    LinearEquiv.ofFinrankEq _ _ (by rw [finrank_eq_card_basis (variableBasis k 5),Fintype.card_fin,six])
  let b := (variableBasis k 5).map e
  obtain ⟨A,c,a,r,T,idom,ir,it,eq,one,big⟩ := product_coordinates s dy v large μ real
    (by omega) b 0
  letI : CommRing A := c
  letI : Algebra k A := a
  letI : IsDomain A := idom
  by_contra! cap
  have small := (Line.regular_net_of_products e r T μ prim ir it eq one (by omega)).2.1
  exact (by decide : ¬ (3 : WithBot ℕ∞) ≤ 2) (big.trans small)

set_option maxHeartbeats 450000 in
theorem residual_six_bound (v : AtVolume s dy (2*(n : ℤ)+8)) (large : 5 ≤ n)
    (f : X ⟶ Y) [IsIso f.c] [IsProper (f ≫ s)]
    (M : X.Modules) [im : Stacks.Ample.IsInvertibleModule X M]
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D]
    (e : M ⊗ divisorSheaf D ≅ (Scheme.Modules.pullback f).obj (sheafDual (canonicalBundle s)))
    (prim : ProductIdentity (productMap (f ≫ s) M))
    (six : sections (f ≫ s) (pointLineClass M) = 6) :
    19 ≤ sections (f ≫ s) ((2 : ℤ) • pointLineClass M) := by
  let q := f ≫ s
  let N : X.Modules := Scheme.Modules.tensorObj M M
  letI iN : Stacks.Ample.IsInvertibleModule X N :=
    inferInstanceAs (Stacks.Ample.IsInvertibleModule X (Scheme.Modules.tensorObj M M))
  letI : M.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k q M
  letI : N.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k q N
  letI := finiteDimensional_globalSectionsOverField k q M
  letI := finiteDimensional_globalSectionsOverField k q N
  have cls : pointLineClass N = (2 : ℤ) • pointLineClass M := by
    rw [two_zsmul]
    exact Stacks.SheafOfModules.picardClass_schemeTensor X M M im im
  have dim : (finrank k (globalSectionsOverField k q M) : ℤ) = 6 :=
    (sections_global q M im).symm.trans six
  have size : finrank k (globalSectionsOverField k q M) = 6 := by omega
  have rank : 19 ≤ finrank k (globalSectionsOverField k q N) :=
    six_bound s dy v large (productMap q M) prim (residual_realized s dy f M D e) size
  have num : (19 : ℤ) ≤ (finrank k (globalSectionsOverField k q N) : ℤ) := by omega
  exact num.trans_eq ((sections_global q N iN).symm.trans (congrArg (sections q) cls))

end Ratio

open Line

set_option maxHeartbeats 600000 in
/-- In particular the intrinsic genus cannot be eleven. -/
theorem no_volume_twenty (v : AtVolume s dy 20) : False := by
  have v₆ : AtVolume s dy (2*((6 : ℕ) : ℤ)+8) := by norm_num; exact v
  obtain ⟨i,hi,tri,⟨pol⟩,h⟩ := exists_line_projection (n:=6) s dy v₆ (by decide)
  letI := hi
  let f := blowUpToBase i.ker
  let q := f ≫ s
  let L := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule Y L := PanelG.threefoldAnticanonicalInvertible s dy
  let H := schemePullbackClassHom f (pointLineClass L)
  let J := exceptionalIdeal i.ker
  letI cart : IsEffectiveCartierDivisor J := Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal i.ker
  letI : IsEffectiveCartierDivisor (J^2) := Stacks.Divisors.isEffectiveCartierDivisor_pow cart 2
  let E := picardClass J
  let B := H-(2 : ℤ) • E
  obtain ⟨mem,prim,_,up⟩ := LineProjection.quadratic_data (n:=6) s dy v₆ (by decide) i tri pol h
  obtain ⟨nz,vx,_⟩ := h
  letI : IsIntegral Y := vy.toIsVariety.toIsIntegral
  letI : IsProper s := isProper_of_isProjectiveMorphism s vy.isProjective
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian Y := {}
  letI : IsNormal Y := isNormal_of_isRegular Y (isRegular_of_smooth_over_field s)
  letI : IsIntegral (blowUp i.ker) := vx.toIsVariety.toIsIntegral
  letI : IsProper f := inferInstanceAs (IsProper (blowUpToBase i.ker))
  letI : IsIso f.c := isIso_c_blowUpToBase_of_isNormal i.ker nz
  letI : IsProper q := isProper_of_isProjectiveMorphism q vx.isProjective
  let M := picardRep B
  letI : Stacks.Ample.IsInvertibleModule (blowUp i.ker) M := isInvertible_picardRep _
  have cl : pointLineClass M = B := picardClass_picardRep _
  obtain ⟨e⟩ := Conic.residual_iso f J L 2 M cl
  have dim : sections q B = 6 := mem.1
  have no : sections q (H-(3 : ℤ) • E) ≤ 0 := mem.2.2.1.trans (by norm_num)
  have high : sections q ((2 : ℤ) • B) ≤ 4*6-6 + sections q (H-(3 : ℤ) • E) := up
  have low := Ratio.residual_six_bound s dy v₆ (by decide) f M (J^2) e prim
    ((congrArg (sections q) cl).trans dim)
  change 19 ≤ sections q ((2 : ℤ) • pointLineClass M) at low
  rw [cl] at low
  omega

end FanoThreefolds.PanelE.GenusBound
