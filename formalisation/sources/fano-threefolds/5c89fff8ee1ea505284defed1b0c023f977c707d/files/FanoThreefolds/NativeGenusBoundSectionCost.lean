import FanoThreefolds.LowGenusSectionBounds
import FanoThreefolds.PanelBMarkedExceptional
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeExactSequenceTwistDivisor

open AlgebraicGeometry CategoryTheory
open Stacks.Divisors (IsEffectiveCartierDivisor picardClass)
open Stacks.Picard (schemePullbackClassHom)
open FanoThreefolds.PanelB.DegreeBound.HighDegree (pairing_with_cartier_curve)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Flag

attribute [local instance] recognitionDivisorInvertible

variable {k : Type u} [Field k] {X Y : Scheme.{u}}

/-- The ordinary dimension of sections, as an integer and on Picard classes. -/
noncomputable def sections (s : X ⟶ Spec (.of k)) (a : X.picardGroup) : ℤ :=
  Module.finrank k (cohomologyOverField k s (picardRep a) 0)

theorem sections_class (s : X ⟶ Spec (.of k)) (M : X.Modules)
    (hM : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf M) :
    sections s (X.picardClass M hM) =
      (Module.finrank k (cohomologyOverField k s M 0) : ℤ) := by
  unfold sections
  exact congrArg (fun n : ℕ => (n : ℤ)) (finrank_cohomologyOverField_eq_of_iso k s
    (nonempty_picardRep_picardClass_iso M hM).some 0)

theorem sections_global (s : X ⟶ Spec (.of k)) (M : X.Modules)
    (hM : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf M) :
    sections s (X.picardClass M hM) =
      (Module.finrank k (globalSectionsOverField k s M) : ℤ) := by
  rw [sections_class,finrank_globalSectionsOverField]

theorem sections_pullback (s : X ⟶ Spec (.of k)) (j : Y ⟶ X) (M : X.Modules)
    [inv : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M] :
    sections (j ≫ s) (schemePullbackClassHom j (X.picardClass M inv)) =
      (Module.finrank k (cohomologyOverField k (j ≫ s) ((Scheme.Modules.pullback j).obj M) 0) : ℤ) := by
  have eq := DelPezzo.CubicPicard.pullbackClass_of_iso j M
    ((Scheme.Modules.pullback j).obj M) inv inferInstance (Iso.refl _)
  rw [eq,sections_class]

private theorem cut_rank (s : X ⟶ Spec (.of k)) [IsProper s] (j : Y ⟶ X)
    [IsClosedImmersion j] (M N : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 N]
    {a : M ⟶ N} {b : N ⟶ (Scheme.Modules.pushforward j).obj ((Scheme.Modules.pullback j).obj N)}
    {w : a ≫ b = 0} (seq : (ShortComplex.mk a b w).ShortExact) :
    Module.finrank k (cohomologyOverField k s N 0) ≤
      Module.finrank k (cohomologyOverField k s M 0) +
      Module.finrank k (cohomologyOverField k (j ≫ s) ((Scheme.Modules.pullback j).obj N) 0) := by
  let C := (Scheme.Modules.pullback j).obj N
  letI : M.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k s M
  letI : N.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k s N
  letI : C.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k (j ≫ s) C
  letI := finiteDimensional_cohomologyOverField_of_isProper k s M 0
  letI := finiteDimensional_cohomologyOverField_of_isProper k s N 0
  letI : ((Scheme.Modules.pushforward j).obj C).IsCoherent :=
    Stacks.AlgebraicGeometry.ProperMapping.isCoherent_X₃_of_shortExact_modules seq
      inferInstance inferInstance
  letI := finiteDimensional_cohomologyOverField_of_isProper k s ((Scheme.Modules.pushforward j).obj C) 0
  obtain ⟨_,inj,exc,_,_⟩ := exists_cohomologyOverField_longExactSequence k s seq
  let a₀ := (cohomologyOverFieldMap k s a 0).hom
  let b₀ := (cohomologyOverFieldMap k s b 0).hom
  have ker : LinearMap.ker b₀ = LinearMap.range a₀ := LinearMap.exact_iff.mp (exc 0)
  have rank := b₀.finrank_range_add_finrank_ker
  rw [ker,LinearMap.finrank_range_of_inj inj] at rank
  have bound := (LinearMap.range b₀).finrank_le
  change Module.finrank k (cohomologyOverField k s N 0) ≤
    Module.finrank k (cohomologyOverField k s M 0) + Module.finrank k (cohomologyOverField k (j ≫ s) C 0)
  rw [finrank_cohomologyOverField_pushforward_of_isClosedImmersion k j s C 0]
  calc
    _ = Module.finrank k (LinearMap.range b₀) + Module.finrank k (cohomologyOverField k s M 0) :=
      rank.symm
    _ = Module.finrank k (cohomologyOverField k s M 0) + Module.finrank k (LinearMap.range b₀) :=
      Nat.add_comm _ _
    _ ≤ _ := Nat.add_le_add_left bound _

/-- The number of conditions imposed by subtracting a Cartier divisor
is bounded by the section space of the actual restriction to it. -/
theorem subtract_cartier (s : X ⟶ Spec (.of k)) [IsProper s]
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D] (a : X.picardGroup) :
    sections s a ≤ sections s (a - picardClass D) +
      sections (D.subschemeι ≫ s) (schemePullbackClassHom D.subschemeι a) := by
  let M := picardRep (a - picardClass D)
  let L := Stacks.Divisors.modulesInvertibleSheaf D
  let N := Stacks.SheafOfModules.schemeTensor X M L
  letI hM : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M :=
    isInvertible_picardRep (a - picardClass D)
  let hL := Stacks.Divisors.isInvertible_invertibleSheaf_picard D
  let hN := Stacks.SheafOfModules.isInvertible_schemeTensor X M L hM hL
  letI inv : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 N := hN.toAlgebraicGeometry
  have cls : X.picardClass N inv = a := by
    refine (Stacks.SheafOfModules.picardClass_schemeTensor X M L hM hL).trans ?_
    change X.picardClass M hM + picardClass D = a
    exact (congrArg (· + picardClass D) (picardClass_picardRep (a - picardClass D))).trans
      (sub_add_cancel a (picardClass D))
  obtain ⟨_,seq⟩ := Stacks.Divisors.isShortExactTwistSequence_canonicalSections D M
  have bound := cut_rank s D.subschemeι M N seq
  have left := sections_class s N inv
  have right := sections_pullback s D.subschemeι N
  rw [cls] at left right
  rw [left,right]
  change (Module.finrank k (cohomologyOverField k s N 0) : ℤ) ≤
    (Module.finrank k (cohomologyOverField k s M 0) : ℤ) +
    Module.finrank k (cohomologyOverField k (D.subschemeι ≫ s)
      ((Scheme.Modules.pullback D.subschemeι).obj N) 0)
  exact_mod_cast bound

/-- The elementary degree bound on any proper integral curve, including
curves without an a priori rational parametrization. -/
theorem curve_bound [IsAlgClosed k] [IsIntegral X] (s : X ⟶ Spec (.of k)) [IsProper s]
    (dim : topologicalKrullDim X = 1) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (nonneg : 0 ≤ invertibleCurveDegree k s dim.le L) :
    (Module.finrank k (cohomologyOverField k s L 0) : ℤ) ≤
      invertibleCurveDegree k s dim.le L + 1 := by
  letI : IsVariety k s := { toIsIntegral := inferInstance }
  letI : IsCurve k s := (isCurve_iff k s).mpr ⟨inferInstance,dim⟩
  letI : IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ s.appTop) :=
    fixedConstants_iso s (recognitionConstantRank s)
  exact finrank_cohomologyOverField_zero_le_invertibleCurveDegree_add_one k s dim.le L nonneg

/-- The surface step of the flag count. Neither vanishing nor surjectivity
of the restriction to the curve is needed. -/
theorem subtract_curve [IsAlgClosed k] (s : X ⟶ Spec (.of k))
    (surf : DelPezzo.IsSmoothProjectiveIntegralSurface s)
    (C : X.IdealSheafData) [IsEffectiveCartierDivisor C] [IsIntegral C.subscheme]
    (dim : topologicalKrullDim C.subscheme = 1) (a : X.picardGroup)
    (nonneg : 0 ≤ DelPezzo.CubicPicard.form s surf a (picardClass C)) :
    sections s a ≤ sections s (a - picardClass C) +
      (DelPezzo.CubicPicard.form s surf a (picardClass C) + 1) := by
  letI : IsProper s := isProper_of_isProjectiveMorphism s surf.1.isProjective
  refine (subtract_cartier s C a).trans (add_le_add le_rfl ?_)
  obtain ⟨L,hl,rfl⟩ := Stacks.SheafOfModules.exists_picardClass_eq X.presheaf X.ringCatIsSheaf a
  letI inv := hl.toAlgebraicGeometry
  change 0 ≤ DelPezzo.CubicPicard.form s surf (X.picardClass L inv) (picardClass C) at nonneg
  change sections (C.subschemeι ≫ s) (schemePullbackClassHom C.subschemeι (X.picardClass L inv)) ≤
    DelPezzo.CubicPicard.form s surf (X.picardClass L inv) (picardClass C) + 1
  have eq := pairing_with_cartier_curve s surf C dim.le L
  rw [eq] at nonneg
  rw [eq]
  let M : X.Modules := L
  exact (sections_pullback s C.subschemeι M (inv := inv)).le.trans
    (curve_bound (C.subschemeι ≫ s) dim ((Scheme.Modules.pullback C.subschemeι).obj M) nonneg)

end FanoThreefolds.PanelE.GenusBound.Flag
