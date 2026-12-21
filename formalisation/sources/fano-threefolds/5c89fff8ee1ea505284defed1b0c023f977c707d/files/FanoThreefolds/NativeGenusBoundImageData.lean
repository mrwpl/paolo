import FanoThreefolds.NativeGenusBoundImageConic
import FanoThreefolds.NativeGenusBoundImageIrregularity
import FanoThreefolds.NativeGenusBoundImageSections
import FanoThreefolds.NativeGenusBoundCriticalReduction

/-! Reduction to the smooth projective image of a minimal system.
Both dimensions in the final product inequalities concern complete
spaces of sections, even when the original subsystem was smaller. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory Module
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.Picard (schemePullbackClassHom)
open MMP.Mori (degreeOn)
open FanoThreefolds.PanelG.RegularCut (cutTwist)

universe u v w
namespace FanoThreefolds.PanelE.GenusBound.Ratio
open Point LowGenus Flag
noncomputable section

attribute [local instance] recognitionDivisorInvertible
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
attribute [local instance] PanelG.RegularCut.cutTwistInvertible PanelG.RegularCut.cutBaseInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
@[instance_reducible] noncomputable local instance imageDataTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {Y Z : Scheme.{u}} {m n : ℕ}
    {V : Type v} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {W : Type w} [AddCommGroup W] [Module k W] [FiniteDimensional k W]

/-- Numerical consequences of the complete and line-projected systems. -/
structure ImageRanks (q : Z ⟶ Spec (.of k)) [IsProjectiveVariety k q] [Smooth q]
    (dz : topologicalKrullDim Z = 3) (L : Z.Modules) [Stacks.Ample.IsInvertibleModule Z L] : Prop where
  size : 8 ≤ sections q (pointLineClass L)
  square : 4 * sections q (pointLineClass L) ≤ sections q ((2 : ℤ) • pointLineClass L) + 5
  line :
    letI := PanelG.threefoldAnticanonicalInvertible q dz
    ∀ (D : Z.IdealSheafData) [IsIntegral D.subscheme] [IsProper (D.subschemeι ≫ q)]
      (d : topologicalKrullDim D.subscheme = 1), degreeOn k q D.subschemeι d.le L = 1 →
      degreeOn k q D.subschemeι d.le (sheafDual (canonicalBundle q)) = 2 →
      4 * sections q (pointLineClass L) ≤ sections q ((2 : ℤ) • pointLineClass L) + 4

/-- All further arguments take place on this polarized threefold.
Its Picard group need not be cyclic. -/
structure ImageData (q : Z ⟶ Spec (.of k)) [IsProjectiveVariety k q] [Smooth q]
    (dz : topologicalKrullDim Z = 3) (L : Z.Modules) [Stacks.Ample.IsInvertibleModule Z L] : Prop
    extends ImageRanks q dz L where
  ample : Scheme.Modules.IsAmple Z L
  regular : Subsingleton (cohomologyOverField k q (SheafOfModules.unit Z.ringCatSheaf) 1)
  primitive : ∃ l : Z.picardGroup →+ ℤ, l (pointLineClass L) = 1
  adjoint :
    letI := PanelG.threefoldAnticanonicalInvertible q dz
    sections q ((2 : ℤ) • pointLineClass L - pointLineClass (sheafDual (canonicalBundle q))) ≤ 1

variable (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3)

set_option maxHeartbeats 550000 in
theorem image_product_bounds (v : AtVolume s dy (2*(n : ℤ)+8)) (large : 5 ≤ n)
    (q : Z ⟶ Spec (.of k)) [vz : IsProjectiveVariety k q] [Smooth q]
    (dz : topologicalKrullDim Z = 3) (L : Z.Modules) [iL : Stacks.Ample.IsInvertibleModule Z L]
    (curves : SmallCurves q dz L) (real : Realized s dy (productMap q L))
    (size : 8 ≤ finrank k (globalSectionsOverField k q L)) :
    ImageRanks q dz L := by
  letI : IsProper q := isProper_of_isProjectiveMorphism q vz.isProjective
  let A : Z.Modules := sheafDual (canonicalBundle q)
  letI : Stacks.Ample.IsInvertibleModule Z A := PanelG.threefoldAnticanonicalInvertible q dz
  let T : Z.Modules := L ⊗ L
  letI iT : Stacks.Ample.IsInvertibleModule Z T :=
    inferInstanceAs (Stacks.Ample.IsInvertibleModule Z (Scheme.Modules.tensorObj L L))
  letI : L.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k q L
  letI : T.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k q T
  letI := finiteDimensional_globalSectionsOverField k q L
  letI := finiteDimensional_globalSectionsOverField k q T
  have cls : pointLineClass T = (2 : ℤ) • pointLineClass L := by
    rw [two_zsmul]
    exact Stacks.SheafOfModules.picardClass_schemeTensor Z L L iL iL
  have one : sections q (pointLineClass L) = (finrank k (globalSectionsOverField k q L) : ℤ) :=
    sections_global q L iL
  have two : sections q ((2 : ℤ) • pointLineClass L) =
      (finrank k (globalSectionsOverField k q T) : ℤ) :=
    (congrArg (sections q) cls.symm).trans (sections_global q T iT)
  obtain ⟨bound,project⟩ := realized_bounds s dy v large (productMap q L) real (by omega)
  change 4 * finrank k (globalSectionsOverField k q L) ≤
    finrank k (globalSectionsOverField k q T) + 5 at bound
  refine ⟨by omega,by omega,?_⟩
  intro D _ _ d deg anti
  let U := LinearMap.ker (recognitionRestriction q L D.subschemeι)
  obtain ⟨_,rank,loss⟩ := curves D d 1 (by decide) (by decide) (by simpa using deg)
  change finrank k (globalSectionsOverField k q L) = finrank k U + 1 + 1 at rank
  have lower := project U (by omega)
  change (finrank k (pairSpace (productMap q L) U) : ℤ) + 6 * ((1 : ℕ) : ℤ) + 5 -
    degreeOn k q D.subschemeι d.le A ≤ (finrank k (globalSectionsOverField k q T) : ℤ) at loss
  change degreeOn k q D.subschemeι d.le A = 2 at anti
  rw [anti] at loss
  omega

private theorem image_size (μ : V →ₗ[k] V →ₗ[k] W) (crit : Critical μ)
    (b : Basis (Fin (m+1)) k V) (j : Z ⟶ AlgebraicGeometry.Proj (polyGrading k m))
    [IsClosedImmersion j] [vz : IsProjectiveVariety k (j ≫ projToSpecCoeff k m)]
    (products : ∀ l, ChartProducts μ b j l) :
    8 ≤ finrank k (globalSectionsOverField k (j ≫ projToSpecCoeff k m) (cutTwist j 1)) := by
  let q := j ≫ projToSpecCoeff k m
  letI : IsProper q := isProper_of_isProjectiveMorphism q vz.isProjective
  letI : IsIntegral Z := vz.toIsVariety.toIsIntegral
  letI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian q
  let L : Z.Modules := cutTwist j 1
  letI : L.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k q L
  letI := finiteDimensional_globalSectionsOverField k q L
  have inj : Function.Injective (imageLinear b j) := (imageLinear_products b j μ products).1
  exact crit.1.trans (LinearMap.finrank_le_finrank_of_injective inj)

set_option maxHeartbeats 700000 in
private theorem critical_data (v : AtVolume s dy (2*(n : ℤ)+8)) (large : 5 ≤ n)
    (μ : V →ₗ[k] V →ₗ[k] W) (real : Realized s dy μ) (crit : Critical μ)
    (b : Basis (Fin (m+1)) k V) :
    ∃ (Z : Scheme.{u}) (j : Z ⟶ AlgebraicGeometry.Proj (polyGrading k m)),
      IsClosedImmersion j ∧
      ∃ (vz : IsProjectiveVariety k (j ≫ projToSpecCoeff k m))
        (sm : Smooth (j ≫ projToSpecCoeff k m)) (dz : topologicalKrullDim Z = 3),
        letI := vz
        letI := sm
        ImageData (j ≫ projToSpecCoeff k m) dz (cutTwist j 1) := by
  let H : Y.Modules := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule Y H := PanelG.threefoldAnticanonicalInvertible s dy
  obtain ⟨R,inj,Z,j,g,hj,vz,sm,dz,dom,face,charts,p,_⟩ := critical_image s dy v large μ real crit b
  letI := hj
  letI := vz
  letI := sm
  letI := dom
  let q := j ≫ projToSpecCoeff k m
  let L : Z.Modules := cutTwist j 1
  let A : Z.Modules := sheafDual (canonicalBundle q)
  letI : Stacks.Ample.IsInvertibleModule Z A := PanelG.threefoldAnticanonicalInvertible q dz
  letI : IsIntegral Z := vz.toIsVariety.toIsIntegral
  let w : Fin (m+1) → Γ(H,⊤) := fun i => R (b i)
  let U := systemDomain H w
  have size := crit.1
  have big := system_domain_big s dy v R inj b (by omega)
  have curves : SmallCurves q dz L := critical_small_curves s dy μ real crit b j dz charts
  have ranks := image_product_bounds s dy v large q dz L curves
    (image_realized s dy U big q g face L p) (image_size μ crit b j charts)
  obtain ⟨l,one,acts⟩ := system_functional s dy v U big g L p
  obtain ⟨f,overk,⟨pol⟩⟩ := conic_in_domain s dy v large R inj b (by omega)
  have gk : f ≫ g ≫ q = (Conic.standard k).subschemeι ≫ projToSpecCoeff k 2 :=
    (congrArg (fun h => f ≫ h) face).trans overk
  have lower : 2 ≤ l (pointLineClass A) :=
    image_anticanonical_bound q dz L curves g f gk ((Scheme.Modules.pullback f).mapIso p ≪≫ pol) l acts
  have adj : sections q ((2 : ℤ) • pointLineClass L - pointLineClass A) ≤ 1 := by
    apply image_rank_one s dy v U big q g face L p l acts
    rw [map_sub,map_zsmul,one,zsmul_eq_mul,Int.cast_id,mul_one]
    omega
  have ample : Scheme.Modules.IsAmple Z L :=
    isAmple_pullback_of_isFinite j _ ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple _ _).2
      (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k m))
  exact ⟨Z,j,hj,vz,sm,dz,ranks,ample,system_irregularity s dy v q w g face,⟨l,one⟩,adj⟩

/-- It now suffices to exclude the numerical data of a smooth
embedded image, with no Fano or rank assumption on that image. -/
theorem genusBound_of_no_image
    (exclude : ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
      (Z : Scheme.{u}) (m : ℕ) (j : Z ⟶ AlgebraicGeometry.Proj (polyGrading K m))
      [IsClosedImmersion j] [IsProjectiveVariety K (j ≫ projToSpecCoeff K m)]
      [Smooth (j ≫ projToSpecCoeff K m)] (dz : topologicalKrullDim Z = 3),
        ¬ ImageData (j ≫ projToSpecCoeff K m) dz (cutTwist j 1)) :
    GenusBoundStatement.{u} := by
  apply genusBound_of_no_critical
  intro K _ _ _ X t _ _ dx r large v crit
  obtain ⟨B,F,fb,ff,μ,_,real,bad⟩ := crit
  letI := fb
  letI := ff
  have size := bad.1
  let m := finrank K B - 1
  let b := Module.finBasisOfFinrankEq K B (show finrank K B = m + 1 by unfold m; omega)
  obtain ⟨Z,j,hj,vz,sm,dz,data⟩ := critical_data t dx v (by omega) μ real bad b
  letI := hj
  letI := vz
  letI := sm
  exact exclude K Z m j dz data

end
end FanoThreefolds.PanelE.GenusBound.Ratio
