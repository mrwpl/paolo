import FanoThreefolds.NativeGenusBoundFreeConic
import FanoThreefolds.NativeGenusBoundCurveCanonical
import FanoThreefolds.NativeGenusBoundConicProducts
import FanoThreefolds.NativeGenusBoundPointCanonical

/-! Projection from a free plane conic in the actual complete
anticanonical system. Its plane generates the base ideal, and the
complete system on the blowup is birational onto its image. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf picardClass)
open Stacks.Picard (schemePullbackClassHom)
open Stacks.ProjectiveFromSections (GeneratesStalks)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelB.DegreeBound.HighDegree (markingConic_integral markingConic_smooth)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Conic
open LowGenus Point Flag GenericNormal GenericLine

attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] PanelG.RegularCut.cutTwistInvertible
@[instance_reducible] noncomputable local instance conicProjectionTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Y : Scheme.{u}} {m n : ℕ}

theorem single_class (f : X ⟶ Y) (D : X.IdealSheafData) [IsEffectiveCartierDivisor D]
    (H : Y.Modules) [invH : Stacks.Ample.IsInvertibleModule Y H]
    (M : X.Modules) [invM : Stacks.Ample.IsInvertibleModule X M]
    (e : M ⊗ divisorSheaf D ≅ (Scheme.Modules.pullback f).obj H) :
    pointLineClass M = schemePullbackClassHom f (pointLineClass H) - picardClass D := by
  let P := (Scheme.Modules.pullback f).obj H
  let iD := Stacks.Divisors.isInvertible_invertibleSheaf_picard D
  letI := isInvertible_pullbackObj f H
  have p := DelPezzo.CubicPicard.pullbackClass_of_iso f H P invH inferInstance (Iso.refl _)
  exact eq_sub_of_add_eq
    ((Stacks.SheafOfModules.picardClass_schemeTensor X M (divisorSheaf D) invM iD).symm.trans
      (((X.picardClass_eq_iff _ _ _ _).2 ⟨e⟩).trans p.symm))

variable [IsAlgClosed k] [CharZero k]

set_option maxHeartbeats 500000 in
private theorem complete_residual [IsIntegral X]
    (s : Y ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim Y = 3) {v : ℤ} (volY : AtVolume s dim v) (large : 4 ≤ m)
    (f : X ⟶ Y) [IsProper f] [Surjective f] [IsIso f.c]
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D]
    (dx : topologicalKrullDim X = 3)
    (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M]
    (e : M ⊗ divisorSheaf D ≅ (Scheme.Modules.pullback f).obj (sheafDual (canonicalBundle s)))
    (gen : GeneratesStalks (id : Γ(M, ⊤) → Γ(M, ⊤)))
    (rank : (m : ℤ) + 3 ≤ sections (f ≫ s) (pointLineClass M))
    (vol : cube (f ≫ s) dx (pointLineClass M) = 2 * (m : ℤ)) :
    ProjectionSystem (f ≫ s) dx M m := by
  have top : sections (f ≫ s) (pointLineClass M) =
      (Module.finrank k (globalSectionsOverField k (f ≫ s) M) : ℤ) :=
    sections_global (f ≫ s) M _
  rw [top] at rank
  let a := Module.finrank k (globalSectionsOverField k (f ≫ s) M) - 7
  have count : Module.finrank k (globalSectionsOverField k (f ≫ s) M) = a + 7 := by
    unfold a
    omega
  have small : m ≤ a + 4 := by omega
  have deg : selfIntersectionNumber k (f ≫ s) (𝟙 _) 3 dx.le M = 2*(m : ℤ) :=
    (class_cube (f ≫ s) dx M).symm.trans vol
  obtain ⟨j,hj,tri,⟨pol⟩,full⟩ := generated_map (f ≫ s) M (a+6) count gen
  letI := hj
  have no : NoTwoProducts j := residual_no_two_products s dim volY f D j tri
    (whiskerRightIso pol (divisorSheaf D) ≪≫ e) full.1
  have bi := birational_small_cube (m := a) (f ≫ s) dx M deg (by omega) (by omega)
    j tri pol full.1 no
  exact ⟨gen,deg,a,j,hj,small,count,tri,⟨pol⟩,full,no,bi⟩

/-- Data on the actual blowup. We keep the source, the exceptional
ideal, both restriction costs and the complete anticanonical map. -/
def ConicProjection (s : Y ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3) (I : Y.IdealSheafData) (n : ℕ) : Prop :=
  let f := blowUpToBase I
  let q := f ≫ s
  let D := exceptionalIdeal I
  letI : IsEffectiveCartierDivisor D := Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal I
  let E := picardClass D
  let L := sheafDual (canonicalBundle s)
  letI := PanelG.threefoldAnticanonicalInvertible s dy
  let H := schemePullbackClassHom f (pointLineClass L)
  let R := schemePullbackClassHom D.subschemeι
  I ≠ ⊥ ∧
    ∃ (proj : IsProjectiveVariety k q) (sm : Smooth q) (dx : topologicalKrullDim (blowUp I) = 3),
      letI := proj
      letI := sm
      letI : IsProper q := isProper_of_isProjectiveMorphism q proj.isProjective
      let A := sheafDual (canonicalBundle q)
      letI := PanelG.threefoldAnticanonicalInvertible q dx
      pointLineClass A = H-E ∧
      Nonempty (A ⊗ divisorSheaf D ≅ (Scheme.Modules.pullback f).obj L) ∧
      RestrictionNumbers (D.subschemeι ≫ q) (R H) (R E) ∧
      Cubics q dx H E (2*(n : ℤ)+8) ∧
      (n : ℤ)+4 ≤ sections q (H-E) ∧
      sections q (H-E) ≤ sections q (H-(2 : ℤ) • E) + 6 ∧
      ProjectionSystem q dx A (n+1)

private theorem double_cost (q : X ⟶ Spec (.of k)) [IsProper q]
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D] (H : X.picardGroup)
    (h : RestrictionNumbers (D.subschemeι ≫ q) (schemePullbackClassHom D.subschemeι H)
      (schemePullbackClassHom D.subschemeι (picardClass D))) :
    sections q (H-picardClass D) ≤ sections q (H-(2 : ℤ) • picardClass D) + 6 := by
  obtain ⟨_,_,_,_,_,cost⟩ := h
  have bound := subtract_cartier q D (H-picardClass D)
  rw [two_zsmul,← sub_sub]
  refine bound.trans (add_le_add le_rfl ?_)
  rw [map_sub]
  exact cost


set_option maxHeartbeats 850000 in
theorem projection_at_conic (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3) (v : AtVolume s dy (2*(n : ℤ)+8)) (large : 5 ≤ n)
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k (n+6))) (comp : CompletePolarization s j)
    (i : (standard k).subscheme ⟶ Y) [IsClosedImmersion i]
    (tri : i ≫ s = (standard k).subschemeι ≫ projToSpecCoeff k 2)
    (pol : (Scheme.Modules.pullback i).obj (PanelG.RegularCut.cutTwist j 1) ≅
      PanelG.RegularCut.cutTwist (standard k).subschemeι 1)
    (fr : bundle i ≅ functions (standard k).subscheme ⊞ functions (standard k).subscheme)
    {r : ℕ} (B : Fin r → polyGrading k (n+6) 1) (ker : i.ker = hyperplaneSystem j B) :
    ConicProjection s dy i.ker n := by
  letI : IsIntegral (standard k).subscheme := markingConic_integral k
  letI : Smooth (i ≫ s) := by rw [tri]; exact markingConic_smooth k
  obtain ⟨nz,vx,sm,dx,clsA⟩ := curve_blowup_anticanonical s dy i (standard_dim k)
  let f := blowUpToBase i.ker
  let q := f ≫ s
  let D := exceptionalIdeal i.ker
  letI : IsIntegral Y := vy.toIsVariety.toIsIntegral
  letI : IsProper s := isProper_of_isProjectiveMorphism s vy.isProjective
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian Y := {}
  letI : IsNormal Y := isNormal_of_isRegular Y (isRegular_of_smooth_over_field s)
  letI : IsIntegral (blowUp i.ker) := isIntegral_blowUp i.ker nz
  letI : IsProper f := inferInstanceAs (IsProper (blowUpToBase i.ker))
  letI : IsIso f.c := isIso_c_blowUpToBase_of_isNormal i.ker nz
  letI : IsDominant f := (isBirational_blowUpToBase i.ker nz).isDominant
  letI : Surjective f := surjective_of_isDominant_of_isClosed_range f f.isClosedMap.isClosed_range
  letI : IsEffectiveCartierDivisor D := Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal i.ker
  letI : IsProjectiveVariety k q := vx
  letI : Smooth q := sm
  letI : IsProper q := isProper_of_isProjectiveMorphism q vx.isProjective
  let L := sheafDual (canonicalBundle s)
  let A := sheafDual (canonicalBundle q)
  letI : Stacks.Ample.IsInvertibleModule Y L := PanelG.threefoldAnticanonicalInvertible s dy
  letI : Stacks.Ample.IsInvertibleModule (blowUp i.ker) A := PanelG.threefoldAnticanonicalInvertible q dx
  let E := picardClass D
  let H := schemePullbackClassHom f (pointLineClass L)
  let polL : (Scheme.Modules.pullback i).obj L ≅ PanelG.RegularCut.cutTwist (standard k).subschemeι 1 :=
    (Scheme.Modules.pullback i).mapIso comp.2.1.some.symm ≪≫ pol
  have data := conic_restriction s i tri fr L polL
  have hv : selfIntersectionNumber k s (𝟙 Y) 3 dy.le L = 2*(n : ℤ)+8 := v.2.2.2
  have orig : cube s dy (pointLineClass L) = 2*(n : ℤ)+8 := (class_cube s dy L).trans hv
  have c := conic_products s dy i.ker nz dx (pointLineClass L) data
  rw [orig] at c
  have cm : Cubics q dx H E (2*(n : ℤ)+8) := c
  have rank : (n : ℤ)+4 ≤ sections q (H-E) := by
    have cost : sections s (pointLineClass L) ≤ sections q (H-E) + 3 :=
      (conic_cost s i.ker nz (pointLineClass L) data).1
    have base : sections s (pointLineClass L) =
        (Module.finrank k (globalSectionsOverField k s L) : ℤ) := sections_global s L _
    have number := anticanonicalVolume_eq_twice_sections_sub_six s dy L (Iso.refl L) v.1
    rw [base] at cost
    omega
  have eqI : (hyperplaneSystem j B).comap f = D :=
    congrArg (fun J : Y.IdealSheafData => J.comap f) ker.symm
  obtain ⟨M,hM,⟨e⟩,gen⟩ := hyperplane_residual j L comp.2.1.some f D B eqI
  letI := hM
  have clsM : pointLineClass M = H-E := single_class f D L M e
  change pointLineClass A = H-E at clsA
  obtain ⟨a⟩ := ((blowUp i.ker).picardClass_eq_iff M A _ _).mp (clsM.trans clsA.symm)
  have vol : cube q dx (pointLineClass M) = 2*((n+1 : ℕ) : ℤ) := by
    have aux : H-E = (1 : ℤ) • H - (1 : ℤ) • E :=
      congrArg₂ (· - ·) (one_smul ℤ H).symm (one_smul ℤ E).symm
    rw [clsM,aux,cm.volume 1 1]
    push_cast
    ring
  have rM : ((n+1 : ℕ) : ℤ)+3 ≤ sections q (pointLineClass M) := by rw [clsM]; omega
  have system := complete_residual (m := n+1) s dy v (by omega) f D dx M e gen rM vol
  exact ⟨nz,vx,sm,dx,clsA,⟨whiskerRightIso a.symm (divisorSheaf D) ≪≫ e⟩,
    data,cm,rank,double_cost q D H data,ProjectionSystem.transport q dx a system⟩

/-- The original threefold furnishes an actual conic with this projection. -/
theorem exists_conic_projection (s : Y ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3) (v : AtVolume s dy (2*(n : ℤ)+8)) (large : 5 ≤ n) :
    ∃ i : (standard k).subscheme ⟶ Y, IsClosedImmersion i ∧
      i ≫ s = (standard k).subschemeι ≫ projToSpecCoeff k 2 ∧ ConicProjection s dy i.ker n := by
  obtain ⟨j,_,comp,i,hi,tri,⟨pol⟩,⟨fr⟩,_,r,B,_,ker⟩ := exists_free_conic s dy v large
  letI := hi
  exact ⟨i,hi,tri,projection_at_conic s dy v large j comp i tri pol fr B ker⟩

end FanoThreefolds.PanelE.GenusBound.Conic
