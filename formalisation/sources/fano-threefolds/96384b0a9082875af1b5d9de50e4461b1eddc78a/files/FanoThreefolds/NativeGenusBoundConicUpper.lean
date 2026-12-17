import FanoThreefolds.NativeGenusBoundConicSquare
import FanoThreefolds.NativeGenusBoundVolumeTwenty

/-! Actual product systems furnished by projection from a free conic.
The systems and their squares are simultaneously included into the
corresponding spaces on the original threefold. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory Module
open Stacks.Picard (schemePullbackClassHom)
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf picardClass)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open MMP.Threefold.Bridges (twistOne)

universe u
namespace FanoThreefolds.PanelE.GenusBound
open Point Flag LowGenus Products Ratio

attribute [local instance] recognitionDivisorInvertible MvPolynomial.gradedAlgebra
attribute [local instance] PanelG.RegularCut.cutTwistInvertible PanelG.RegularCut.cutBaseInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
@[instance_reducible] noncomputable local instance conicUpperTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {Y X : Scheme.{u}} {n m : ℕ}
    (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3)

namespace Conic

set_option maxHeartbeats 550000 in
theorem ConicProjection.quadratic_data
    (v : AtVolume s dy (2*((n+2 : ℕ) : ℤ)+8)) (large : 6 ≤ n)
    (i : (standard k).subscheme ⟶ Y) [IsClosedImmersion i]
    (base : i ≫ s = (standard k).subschemeι ≫ projToSpecCoeff k 2)
    (h : ConicProjection s dy i.ker (n+2))
    (j : blowUp i.ker ⟶ AlgebraicGeometry.Proj (polyGrading k m)) [IsProper j]
    (tri : j ≫ projToSpecCoeff k m = blowUpToBase i.ker ≫ s)
    (pol : (Scheme.Modules.pullback j).obj (twistOne k m) ≅
      sheafDual (canonicalBundle (blowUpToBase i.ker ≫ s))) (nd : NoSurfaceDrop j) :
    let f := blowUpToBase i.ker
    let q := f ≫ s
    letI := PanelG.threefoldAnticanonicalInvertible s dy
    let H := schemePullbackClassHom f (pointLineClass (sheafDual (canonicalBundle s)))
    let E := picardClass (exceptionalIdeal i.ker)
    let B := H-(2 : ℤ) • E
    letI : Stacks.Ample.IsInvertibleModule _ (picardRep B) := isInvertible_picardRep _
    IsProper q ∧ ProductIdentity (productMap q (picardRep B)) ∧
    Realized s dy (productMap q (picardRep B)) ∧ sections q B = (n : ℤ) ∧
    sections q ((2 : ℤ) • B) ≤ 4*(n : ℤ)-6 + max 0 ((n : ℤ)-7) := by
  intro f q H E B
  obtain ⟨rank,member,third⟩ := ConicProjection.members (n:=n) s dy v large i.ker
    (centre_dimension i).le h j tri pol nd
  have van := ConicProjection.negative_vanishing s dy v i base h
  obtain ⟨nz,vx,sm,dx,cls,_,_,cub,_⟩ := h
  letI : IsIntegral Y := vy.toIsVariety.toIsIntegral
  letI : IsProper s := isProper_of_isProjectiveMorphism s vy.isProjective
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian Y := {}
  letI : IsNormal Y := isNormal_of_isRegular Y (isRegular_of_smooth_over_field s)
  letI : IsIntegral (blowUp i.ker) := vx.toIsVariety.toIsIntegral
  letI : IsProper f := inferInstanceAs (IsProper (blowUpToBase i.ker))
  letI : IsIso f.c := isIso_c_blowUpToBase_of_isNormal i.ker nz
  letI : IsDominant f := (isBirational_blowUpToBase i.ker nz).isDominant
  letI : Surjective f := surjective_of_isDominant_of_isClosed_range f f.isClosedMap.isClosed_range
  letI : IsProjectiveVariety k q := vx
  letI : Smooth q := sm
  letI : IsProper q := isProper_of_isProjectiveMorphism q vx.isProjective
  let J := exceptionalIdeal i.ker
  letI cart : IsEffectiveCartierDivisor J := Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal i.ker
  letI : IsEffectiveCartierDivisor (J^2) := Stacks.Divisors.isEffectiveCartierDivisor_pow cart 2
  let L := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule Y L := PanelG.threefoldAnticanonicalInvertible s dy
  let M := picardRep B
  letI : Stacks.Ample.IsInvertibleModule (blowUp i.ker) M := isInvertible_picardRep _
  have cl : pointLineClass M = H-(2 : ℤ) • E := picardClass_picardRep _
  obtain ⟨e⟩ := residual_iso f J L 2 M cl
  have bound := quadratic_bound (n:=n) q dx H E cub cls large rank member van j tri pol nd
  exact ⟨inferInstance,residual_product_identity s dy v f M (J^2) e,
    residual_realized s dy f M (J^2) e,rank,bound.trans (add_le_add le_rfl third)⟩

end Conic

namespace Ratio

/-- Use bundled spaces so the dimension assertions and the multiplicative
compatibility can both be transported with the original field. -/
def UpperSystem (n : ℕ) : Prop :=
  ∃ (V W : ModuleCat.{u} k) (μ : V →ₗ[k] V →ₗ[k] W),
    FiniteDimensional k V ∧ FiniteDimensional k W ∧
    ProductIdentity μ ∧ Realized s dy μ ∧ finrank k V = n ∧
    (finrank k W : ℤ) ≤ 4*(n : ℤ)-6 + max 0 ((n : ℤ)-7)

private theorem package_upper (q : X ⟶ Spec (.of k)) [IsProper q] (M : X.Modules)
    [im : Stacks.Ample.IsInvertibleModule X M] (prim : ProductIdentity (productMap q M))
    (real : Realized s dy (productMap q M))
    (rank : sections q (pointLineClass M) = (n : ℤ))
    (cap : sections q ((2 : ℤ) • pointLineClass M) ≤ 4*(n : ℤ)-6 + max 0 ((n : ℤ)-7)) :
    UpperSystem s dy n := by
  let N : X.Modules := Scheme.Modules.tensorObj M M
  letI iN : Stacks.Ample.IsInvertibleModule X N :=
    inferInstanceAs (Stacks.Ample.IsInvertibleModule X (Scheme.Modules.tensorObj M M))
  letI : M.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k q M
  letI : N.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k q N
  have cls : pointLineClass N = (2 : ℤ) • pointLineClass M := by
    rw [two_zsmul]
    exact Stacks.SheafOfModules.picardClass_schemeTensor X M M im im
  have dim : (finrank k (globalSectionsOverField k q M) : ℤ) = (n : ℤ) :=
    (sections_global q M im).symm.trans rank
  have up : (finrank k (globalSectionsOverField k q N) : ℤ) ≤
      4*(n : ℤ)-6 + max 0 ((n : ℤ)-7) :=
    (sections_global q N iN).symm.trans_le ((congrArg (sections q) cls).trans_le cap)
  exact ⟨globalSectionsOverField k q M,globalSectionsOverField k q N,productMap q M,
    finiteDimensional_globalSectionsOverField k q M,finiteDimensional_globalSectionsOverField k q N,
    prim,real,Int.ofNat_inj.mp dim,up⟩

set_option maxHeartbeats 550000 in
theorem conic_upper (v : AtVolume s dy (2*((n+2 : ℕ) : ℤ)+8)) (large : 6 ≤ n) :
    UpperSystem s dy n := by
  obtain ⟨i,hi,base,h,m,j,hj,tri,⟨pol⟩,_,nd,_⟩ :=
    Conic.exists_small_conic_projection s dy v (by omega)
  letI := hi
  letI := hj
  obtain ⟨pr,prim,real,rank,cap⟩ := Conic.ConicProjection.quadratic_data (n:=n)
    s dy v large i base h j tri pol nd
  let f := blowUpToBase i.ker
  let q := f ≫ s
  letI : IsProper q := pr
  letI := PanelG.threefoldAnticanonicalInvertible s dy
  let H := schemePullbackClassHom f (pointLineClass (sheafDual (canonicalBundle s)))
  let E := picardClass (exceptionalIdeal i.ker)
  let B := H-(2 : ℤ) • E
  let M := picardRep B
  letI : Stacks.Ample.IsInvertibleModule (blowUp i.ker) M := isInvertible_picardRep _
  have cl : pointLineClass M = B := picardClass_picardRep _
  exact package_upper (n:=n) s dy q M prim real ((congrArg (sections q) cl).trans rank)
    (by rw [cl]; exact cap)

end Ratio

/-- Exclusion at volume twenty-four only needs the six-section bound. -/
theorem no_volume_twentyfour (v : AtVolume s dy 24) : False := by
  have v₈ : AtVolume s dy (2*((6+2 : ℕ) : ℤ)+8) := by norm_num; exact v
  obtain ⟨V,W,μ,vf,wf,prim,real,rank,cap⟩ := Ratio.conic_upper (n:=6) s dy v₈ (by decide)
  letI := vf
  letI := wf
  have low := Ratio.six_bound (n:=8) s dy v₈ (by decide) μ prim real rank
  omega

end FanoThreefolds.PanelE.GenusBound
