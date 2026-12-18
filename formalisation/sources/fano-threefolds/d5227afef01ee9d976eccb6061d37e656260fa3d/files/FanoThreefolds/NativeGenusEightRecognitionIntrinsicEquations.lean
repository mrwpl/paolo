import FanoThreefolds.NativeGenusEightRecognitionOrderData
import FanoThreefolds.NativeGenusEightRecognitionTangentSystem
import FanoThreefolds.NativeGenusEightRecognitionMinorDivision
import FanoThreefolds.NativeGenusEightRecognitionMarkedLevels
import FanoThreefolds.NativeGenusEightRecognitionProjectedEquations

/-! Intrinsic construction of the coordinates on the original threefold. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf picardClass)
open Stacks.Picard (schemePullbackClassHom schemePullbackClass_comp)
open Stacks.ProjectiveFromSections (GeneratesStalks exists_mem_nvCover_of_generatesStalks)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open MMP.Threefold.Bridges (twistOne)

universe u
namespace FanoThreefolds.PanelE.GenusEightRecognition

open GenusBound GenusBound.Flag GenusBound.Point LowGenus
attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] PanelG.RegularCut.cutBaseInvertible PanelG.RegularCut.cutTwistInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
@[instance_reducible] noncomputable local instance intrinsicTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y : Scheme.{u}} {n : ℕ}

open Pfaffian
open PanelG.RegularCut (cutTwist)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
theorem intrinsic_equations
    (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim Y = 3) (v : AtVolume s dim 14)
    (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 9)) [IsClosedImmersion i]
    (hi : CompletePolarization s i) :
    ∃ b : Fin 15 → polyGrading k 9 1, Submodule.span k (Set.range b) = ⊤ ∧
      LinearIndependent k (Slice.equations b) ∧
      ∀ w, PanelG.RegularCut.equationIdeal (Slice.equations b w) ≤ i.ker := by
  letI : IsIntegral Y := vy.toIsVariety.toIsIntegral
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian Y := {}
  letI : IsNormal Y := isNormal_of_isRegular Y (isRegular_of_smooth_over_field s)
  letI : MMP.Mori.IsVariety k s := vy.toIsVariety
  letI : SmoothOfRelativeDimension 3 s := MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 dim
  let H := sheafDual (canonicalBundle s)
  letI invH : Stacks.Ample.IsInvertibleModule Y H := PanelG.threefoldAnticanonicalInvertible s dim
  let h := pointLineClass H
  have div : Division (productMap s H) :=
    divide_minor s dim H (Iso.refl H) v.1
      (indexOneAnticanonicalGenerator s dim v.1 v.2.1 v.2.2.1)
  obtain ⟨p,hp,cl,nz,proj,sm,dx,⟨base⟩,gen⟩ := tangent_point s dim v
  letI := cl
  letI := proj
  letI := sm
  let f := blowUpToBase p.ker
  let q := f ≫ s
  let E := exceptionalIdeal p.ker
  let K := sheafDual (canonicalBundle q)
  letI : Stacks.Ample.IsInvertibleModule _ K := PanelG.threefoldAnticanonicalInvertible q dx
  letI : IsProper q := isProper_of_isProjectiveMorphism q proj.isProjective
  letI : IsIntegral (blowUp p.ker) := isIntegral_blowUp p.ker nz
  letI : IsLocallyNoetherian (blowUp p.ker) := LocallyOfFiniteType.isLocallyNoetherian q
  letI : IsProper f := inferInstanceAs (IsProper (blowUpToBase p.ker))
  letI : IsIso f.c := isIso_c_blowUpToBase_of_isNormal p.ker nz
  letI : IsDominant f := (isBirational_blowUpToBase p.ker nz).isDominant
  letI : Surjective f := surjective_of_isDominant_of_isClosed_range f f.isClosedMap.isClosed_range
  letI cart : IsEffectiveCartierDivisor E := Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal p.ker
  letI : IsEffectiveCartierDivisor (E^2) := Stacks.Divisors.isEffectiveCartierDivisor_pow cart 2
  obtain ⟨ck,z,m,m2,j,hj,face,ci,_⟩ := tangent_system s dim v p hp nz dx base gen
  letI := hj
  let a := markedClass p h 1 2
  let b := markedClass p h 1 1
  let M := picardRep a
  let N := picardRep b
  letI : Stacks.Ample.IsInvertibleModule _ M := isInvertible_picardRep a
  letI : Stacks.Ample.IsInvertibleModule _ N := isInvertible_picardRep b
  have ha : pointLineClass M = a := picardClass_picardRep _
  have hb : pointLineClass N = b := picardClass_picardRep _
  have eq : pointLineClass M = pointLineClass K := ha.trans ck.symm
  obtain ⟨u⟩ := ((blowUp p.ker).picardClass_eq_iff M K _ _).mp eq
  let pol : cutTwist j 1 ≅ M := ci.2.1.some ≪≫ u.symm
  let cut : M ⊗ divisorSheaf (E^2) ≅ (Scheme.Modules.pullback f).obj H :=
    whiskerRightIso u _ ≪≫ base
  have prim := residual_product_identity s dim v f M (E^2) cut
  have B : pointLineClass M = schemePullbackClassHom f h - (2 : ℤ) • picardClass E :=
    ha.trans (congrArg (· - (2 : ℤ) • picardClass E) (one_smul ℤ (schemePullbackClassHom f h)))
  have C : pointLineClass N = schemePullbackClassHom f h - picardClass E := by
    rw [hb]
    change (1 : ℤ) • schemePullbackClassHom f h - (1 : ℤ) • picardClass E = _
    rw [one_smul,one_smul]
  obtain ⟨⟨e⟩,⟨n⟩⟩ := marked_steps f E H M N B C
  have hv : cube s dim h = 14 := (class_cube s dim H).trans v.2.2.2
  have cv : cube q dx (pointLineClass M) = 6 := by
    rw [B]
    exact (tangent_cube s dim p hp nz dx h).trans (by rw [hv]; decide)
  have dj := tangent_dimension q dx M cv j face pol
  obtain ⟨dv,dw⟩ := square_count q M (by rw [ha]; exact m) (by rw [ha]; exact m2)
  obtain ⟨w,em,en,rm,rn,hw,we,hm,hn,om,on',kn⟩ := order_data s dim v p hp nz z m
  exact equations_through_projection s f H div i hi hi.2.1.some j ci dj E M N e n pol
    prim dv dw w hw we em en rm rn hm hn om on' kn


end FanoThreefolds.PanelE.GenusEightRecognition
