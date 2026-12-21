import FanoThreefolds.NativeGenusBoundPrimitiveSurface
import FanoThreefolds.NativeGenusBoundSubsystemMap
import FanoThreefolds.PanelEResidualRegularFirstMember
import FanoThreefolds.PanelEPointFiniteBase
import DelPezzo.CubicLinesPicardClasses

/-! Restriction across the base locus of a primitive subsystem, and the
integral functional on the Picard group of the projective image. -/

open AlgebraicGeometry CategoryTheory Module Opposite TopologicalSpace
open Stacks.Divisors (IsEffectiveCartierDivisor)
open Stacks.Picard (schemePullbackClassHom)

universe u v
namespace FanoThreefolds.PanelE.GenusBound.Ratio
open LowGenus

attribute [local instance] recognitionDivisorInvertible

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {Y Z : Scheme.{u}} {m : ℕ}
    {V : Type v} [AddCommGroup V] [Module k V]

private theorem specializes_in_scheme (X : Scheme.{u}) [IsIntegral X] (x : X) :
    genericPoint X ⤳ x := genericPoint_specializes x

private theorem strict_specialization (D : Y.IdealSheafData) [IsLocallyNoetherian Y]
    [IsIntegral D.subscheme] [eff : IsEffectiveCartierDivisor D] (U : Y.Opens)
    (good : D.subschemeι (genericPoint D.subscheme) ∈ U)
    (y : Y) (mem : y ∈ D.support) (hy : y ∉ U) :
    (2 : ℕ∞) ≤ codimension (IrreducibleCloseds.closureSingleton y) := by
  let η := D.subschemeι (genericPoint D.subscheme)
  have spec : η ⤳ y :=
    (specializes_in_scheme D.subscheme ⟨y,mem⟩).map D.subschemeι.continuous
  have ne : η ≠ y := fun h => hy (h ▸ (show η ∈ U from good))
  have le : y ≤ η := spec
  have lt : y < η := le.lt_of_not_ge fun h => ne (spec.antisymm h).eq
  have one : Order.coheight η = 1 := by
    rw [coheight_eq_codimension_closureSingleton]
    exact fixedCartier_component_generic_codimension D eff (genericPoint D.subscheme)
      (by rw [genericPoints_eq_singleton]; exact Set.mem_singleton _)
  have bound := Order.coheight_add_one_le lt
  rw [one,coheight_eq_codimension_closureSingleton] at bound
  exact bound

set_option maxHeartbeats 500000 in
/-- A system containing two independent anticanonical sections is
defined at every point of codimension at most one. -/
theorem system_domain_big [IsAlgClosed k] [CharZero k]
    (s : Y ⟶ Spec (.of k)) [variety : IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3) {d : ℤ} (v : AtVolume s dy d)
    (R : V →ₗ[k] globalSectionsOverField k s (sheafDual (canonicalBundle s)))
    (inj : Function.Injective R) (b : Basis (Fin (m+1)) k V) (rank : 2 ≤ finrank k V) :
    letI := PanelG.threefoldAnticanonicalInvertible s dy
    let U := systemDomain (sheafDual (canonicalBundle s)) (fun i => R (b i))
    ∀ y : Y, y ∉ U → (2 : ℕ∞) ≤ codimension (IrreducibleCloseds.closureSingleton y) := by
  let H : Y.Modules := sheafDual (canonicalBundle s)
  letI invH : Stacks.Ample.IsInvertibleModule Y H := PanelG.threefoldAnticanonicalInvertible s dy
  letI : IsIntegral Y := variety.toIsVariety.toIsIntegral
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  let U := systemDomain H (fun i => R (b i))
  change ∀ y : Y, y ∉ U → (2 : ℕ∞) ≤ codimension (IrreducibleCloseds.closureSingleton y)
  obtain ⟨gen,_⟩ := intrinsic_numbers s dy v.1 v.2.1 v.2.2.1
  rw [finrank_eq_card_basis b, Fintype.card_fin] at rank
  let i : Fin (m+1) := 0
  let j : Fin (m+1) := ⟨1,rank⟩
  have ij : i ≠ j := by simp [i,j]
  let t := Stacks.SheafOfModules.sectionsOfTop H (R (b i))
  have et : t.eval (op ⊤) = R (b i) := Stacks.SheafOfModules.sectionsOfTop_eval_top H _
  have nz : t.eval (op ⊤) ≠ 0 := et.trans_ne ((map_ne_zero_iff R inj).mpr (b.ne_zero i))
  let D := zeroScheme Y H (t.eval (op ⊤))
  letI : IsIntegral D.subscheme := primitiveAmpleMember_isIntegral s dy H v.1 gen t nz
  letI : IsEffectiveCartierDivisor D := isEffectiveCartierDivisor_zeroScheme_of_ne_zero H _ nz
  have ne : pullbackGlobalSections D.subschemeι H (R (b j)) ≠ 0 := by
    intro vanish
    have mem : R (b j) ∈ Submodule.span k {R (b i)} := by
      have ker : LinearMap.ker (recognitionRestriction s H D.subschemeι) =
          Submodule.span k {R (b i)} :=
        (anticanonicalMemberKernel s dy H (Iso.refl H) v.1 t nz).2.trans
          (congrArg (fun x : globalSectionsOverField k s H => Submodule.span k {x}) et)
      rw [← ker]
      exact (pullbackGlobalSections_eq_pullbackSectionTop D.subschemeι H (R (b j))).symm.trans vanish
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp mem
    have eq : a • b i = b j := inj ((map_smul R a (b i)).trans ha)
    apply b.linearIndependent.notMem_span j
    rw [← eq]
    exact Submodule.smul_mem _ a (Submodule.subset_span ⟨i,ij,rfl⟩)
  have good : D.subschemeι (genericPoint D.subscheme) ∈ U :=
    Opens.mem_iSup.mpr ⟨j,fixedPrime_nonvanishing D H (R (b j)) ne⟩
  intro y hy
  refine strict_specialization D U good y ?_ hy
  unfold D
  rw [et]
  by_contra outside
  exact hy (Opens.mem_iSup.mpr
    ⟨i,(mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme H (R (b i)) y).2 outside⟩)

private theorem pullback_line_class (g : Y ⟶ Z) (M : Z.Modules)
    [Stacks.Ample.IsInvertibleModule Z M] :
    letI := isInvertible_pullbackObj g M
    schemePullbackClassHom g (pointLineClass M) =
      pointLineClass ((Scheme.Modules.pullback g).obj M) :=
  DelPezzo.CubicPicard.pullbackClass_of_iso g M _ _ _ (Iso.refl _)

set_option maxHeartbeats 500000 in
theorem picard_big_open (s : Y ⟶ Spec (.of k)) [variety : IsProjectiveVariety k s]
    [Smooth s] (U : Y.Opens)
    (big : ∀ y : Y, y ∉ U → (2 : ℕ∞) ≤ codimension (IrreducibleCloseds.closureSingleton y)) :
    Function.Bijective (schemePullbackClassHom U.ι) := by
  letI : IsIntegral Y := variety.toIsVariety.toIsIntegral
  letI : IsProper s := isProper_of_isProjectiveMorphism s variety.isProjective
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  have regular := isRegular_of_smooth_over_field s
  letI : IsNormal Y := isNormal_of_isRegular Y regular
  constructor
  · intro a b hab
    let M := picardRep a
    let N := picardRep b
    letI : Stacks.Ample.IsInvertibleModule Y M := isInvertible_picardRep a
    letI : Stacks.Ample.IsInvertibleModule Y N := isInvertible_picardRep b
    letI := isInvertible_pullbackObj U.ι M
    letI := isInvertible_pullbackObj U.ι N
    have ea : pointLineClass M = a := picardClass_picardRep a
    have eb : pointLineClass N = b := picardClass_picardRep b
    rw [← ea,← eb,pullback_line_class,pullback_line_class] at hab
    obtain ⟨e⟩ := (U.toScheme.picardClass_eq_iff _ _ _ _).mp hab
    rw [← ea,← eb]
    apply (Y.picardClass_eq_iff M N _ _).mpr
    exact nonempty_iso_of_nonempty_restrict_iso U (two_le_depth_stalk_of_notMem_of_two_le_codimension U big)
      M N (SheafOfModules.isCoherent_of_isInvertible k s M) (isReflexive_of_isInvertible Y M)
      (SheafOfModules.isCoherent_of_isInvertible k s N) (isReflexive_of_isInvertible Y N)
      ⟨(Scheme.Modules.restrictFunctorIsoPullback U.ι).app M ≪≫ e ≪≫
        ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app N).symm⟩
  · intro a
    let M := picardRep a
    letI : Stacks.Ample.IsInvertibleModule U.toScheme M := isInvertible_picardRep a
    obtain ⟨N,invN,⟨e⟩⟩ := exists_isInvertible_pullback_iso_of_isLocallyNoetherian U M
      (fun y _ => by
        letI := regular.isRegularLocalRing_stalk y
        exact IsRegularLocalRing.uniqueFactorizationMonoid _)
    letI : Stacks.Ample.IsInvertibleModule Y N :=
      (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ N).1 invN
    refine ⟨pointLineClass N,?_⟩
    have idM : schemePullbackClassHom U.ι (pointLineClass N) = pointLineClass M :=
      DelPezzo.CubicPicard.pullbackClass_of_iso U.ι N M invN _ e.symm
    exact idM.trans (picardClass_picardRep a)

/-- Integral coefficients of the pullback of every line bundle on the
image, normalized by the actual polarization. -/
theorem system_functional [IsAlgClosed k] [CharZero k]
    (s : Y ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3) {d : ℤ} (v : AtVolume s dy d)
    (U : Y.Opens) (big : ∀ y : Y, y ∉ U →
      (2 : ℕ∞) ≤ codimension (IrreducibleCloseds.closureSingleton y))
    (g : U.toScheme ⟶ Z) (L : Z.Modules) [Stacks.Ample.IsInvertibleModule Z L]
    (p : (Scheme.Modules.pullback g).obj L ≅
      (Scheme.Modules.pullback U.ι).obj (sheafDual (canonicalBundle s))) :
    ∃ l : Z.picardGroup →+ ℤ, l (pointLineClass L) = 1 ∧
      ∀ a, schemePullbackClassHom g a = l a • schemePullbackClassHom g (pointLineClass L) := by
  let H : Y.Modules := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule Y H := PanelG.threefoldAnticanonicalInvertible s dy
  letI := isInvertible_pullbackObj U.ι H
  have pulled : schemePullbackClassHom g (pointLineClass L) =
      pointLineClass ((Scheme.Modules.pullback U.ι).obj H) :=
    DelPezzo.CubicPicard.pullbackClass_of_iso g L _ _ _ p
  have eq : schemePullbackClassHom g (pointLineClass L) =
      schemePullbackClassHom U.ι (pointLineClass H) :=
    pulled.trans (pullback_line_class U.ι H).symm
  have gen : Function.Bijective (zmultiplesHom Y.picardGroup (pointLineClass H)) :=
    (intrinsic_numbers s dy v.1 v.2.1 v.2.2.1).1
  let E := (AddEquiv.ofBijective _ gen).trans
    (AddEquiv.ofBijective (schemePullbackClassHom U.ι) (picard_big_open s U big))
  let l := E.symm.toAddMonoidHom.comp (schemePullbackClassHom g)
  have eval (a : Z.picardGroup) : schemePullbackClassHom g a =
      l a • schemePullbackClassHom g (pointLineClass L) := by
    have e : schemePullbackClassHom U.ι (l a • pointLineClass H) =
        schemePullbackClassHom g a := E.apply_symm_apply _
    rw [map_zsmul,← eq] at e
    exact e.symm
  refine ⟨l,?_,eval⟩
  apply E.injective
  change E (E.symm (schemePullbackClassHom g (pointLineClass L))) =
    schemePullbackClassHom U.ι ((1 : ℤ) • pointLineClass H)
  rw [E.apply_symm_apply,one_zsmul,eq]

end FanoThreefolds.PanelE.GenusBound.Ratio
