import DelPezzo.CanonicalNegative
import StacksFrontier.AlgebraicGeometry.Curves.LinearSeriesMorphism
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeCanonicalSection
import StacksFrontier.AlgebraicGeometry.Constructions.GeneratingSectionsRestrict
import StacksFrontier.AlgebraicGeometry.Variety.Curve.NonpositiveDegreeSection

open CategoryTheory AlgebraicGeometry
open Stacks.NonvanishingOpen (nonvanishingOpen)
open Stacks.Divisors (IsEffectiveCartierDivisor modulesInvertibleSheaf canonicalSection)

universe u

namespace DelPezzo

/-- When h⁰(O(D)) exceeds h⁰(O), some section is nonzero on the Cartier subscheme itself.
The comparison uses the kernel of restriction on actual global sections. -/
theorem exists_nonzero_cartier_restriction {k : Type u} [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (D : X.IdealSheafData)
    [IsEffectiveCartierDivisor D] :
    let F := SheafOfModules.evaluation X.ringCatSheaf (Opposite.op (⊤ : X.Opens)) ⋙
      ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom
    let O := SheafOfModules.unit X.ringCatSheaf
    FiniteDimensional k (F.obj O) →
      Module.finrank k (F.obj O) < Module.finrank k (F.obj (modulesInvertibleSheaf D)) →
      ∃ t : Γ(modulesInvertibleSheaf D, ⊤), pullbackGlobalSections D.subschemeι
        (modulesInvertibleSheaf D) t ≠ 0 := by
  intro F O hfinite hlt
  let L := modulesInvertibleSheaf D
  let i := D.subschemeι
  let a := L.unitHomEquiv.symm (Stacks.Divisors.canonicalSections D)
  let b := (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app L
  obtain ⟨hab, hseq⟩ := Stacks.Divisors.isShortExactUnitSequence_canonicalSections D
  obtain ⟨_, _, hfg, _, _⟩ := exists_cohomologyOverField_longExactSequence k f hseq
  let e (M : X.Modules) := cohomologyOverFieldZeroEquivSections k f M
  have nat {M N : X.Modules} (v : M ⟶ N) (x : cohomologyOverField k f M 0) :
      e N (cohomologyOverFieldMap k f v 0 x) = v.app ⊤ (e M x) :=
    cohomologyOverFieldZeroEquivSections_cohomologyOverFieldMap k f v x
  by_contra! hall
  have hsurj : Function.Surjective (F.map a) := by
    intro x
    obtain ⟨y, hy⟩ := (e L).surjective (show Γ(L, ⊤) from x)
    have hb : b.app ⊤ x = 0 :=
      (AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_unit i L x).symm.trans (hall x)
    have heq : cohomologyOverFieldMap k f b 0 y = 0 := by
      apply (e _).injective
      calc
        _ = b.app ⊤ (e L y) := nat b y
        _ = b.app ⊤ x := congrArg (fun v : Γ(L, ⊤) => b.app ⊤ v) hy
        _ = 0 := hb
        _ = e _ 0 := (cohomologyOverFieldZeroEquivSections_zero k f _).symm
    obtain ⟨c, hc⟩ := ((hfg 0) y).mp heq
    exact ⟨e O c, (nat a c).symm.trans ((congrArg (e L) hc).trans hy)⟩
  exact hlt.not_ge <| LinearMap.finrank_le_finrank_of_surjective (f := (F.map a).hom) hsurj

namespace CastelnuovoSurface

variable {k : Type u} [Field k] [IsAlgClosed k] (A : CastelnuovoSurface k)

/-- A moving prime admits a second section of its actual Cartier line bundle generating
at a point of the prime. The section of that line bundle defining the prime is canonical. -/
theorem exists_section_generating_on_prime (C : MMP.Mori.PrimeDivisor A.X)
    (h : 2 ≤ Module.finrank k (A.divisorSections (Finsupp.single C 1))) :
    letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
    letI : Smooth A.s := A.surface.2.1
    letI : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
    letI : IsNormal A.X := isNormal_of_isRegular A.X (isRegular_of_smooth_over_field A.s)
    letI : IsEffectiveCartierDivisor C.idealSheaf :=
      MMP.Threefold.Resolution.isEffectiveCartierDivisor_idealSheaf_of_isSmoothScheme
        ((MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1) C
    ∃ (t : Γ(modulesInvertibleSheaf C.idealSheaf, ⊤)) (y : C.idealSheaf.subscheme),
      C.idealSheaf.subschemeι y ∈ nonvanishingOpen A.X (modulesInvertibleSheaf C.idealSheaf) t := by
  letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
  letI : MMP.Mori.IsVariety k A.s := A.surface.1.toIsVariety
  letI : Smooth A.s := A.surface.2.1
  letI : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
  letI : IsNormal A.X := isNormal_of_isRegular A.X (isRegular_of_smooth_over_field A.s)
  letI : CompactSpace A.X := QuasiCompact.compactSpace_of_compactSpace A.s
  let sm := (MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1
  let I := C.idealSheaf
  letI : IsEffectiveCartierDivisor I :=
    MMP.Threefold.Resolution.isEffectiveCartierDivisor_idealSheaf_of_isSmoothScheme sm C
  letI : IsIntegral I.subscheme := C.integral
  let L := modulesInvertibleSheaf I
  let O := SheafOfModules.unit A.X.ringCatSheaf
  let F := SheafOfModules.evaluation A.X.ringCatSheaf (Opposite.op (⊤ : A.X.Opens)) ⋙
    ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of k)).inv ≫ A.s.appTop).hom
  obtain ⟨ec⟩ := MMP.Threefold.Resolution.nonempty_divisorialSheaf_single_iso_invertibleSheaf'
    C inferInstance (MMP.Threefold.Resolution.isCartier_of_isSmoothScheme sm (Finsupp.single C 1))
  have hsec : Module.finrank k (A.divisorSections (Finsupp.single C 1)) =
      Module.finrank k (F.obj L) := (F.mapIso ec).toLinearEquiv.finrank_eq
  obtain ⟨e0⟩ := structureSheaf_cohomology_zero_equiv A.s
  let e : F.obj O ≃ₗ[k] k :=
    (cohomologyOverFieldZeroIsoSections k A.s O).toLinearEquiv.symm.trans e0
  letI : FiniteDimensional k (F.obj O) := FiniteDimensional.of_injective e.toLinearMap e.injective
  have hone : Module.finrank k (F.obj O) = 1 := e.finrank_eq.trans (Module.finrank_self k)
  obtain ⟨t, ht⟩ := exists_nonzero_cartier_restriction A.s I inferInstance
    (by change Module.finrank k (F.obj O) < Module.finrank k (F.obj L); omega)
  let v := pullbackGlobalSections I.subschemeι L t
  have hn := nonempty_nonvanishingLocus_of_ne_zero _ v ht
  rw [nonvanishingLocus_sectionsOfTop_eq] at hn
  obtain ⟨y, hy⟩ := hn
  change y ∈ nonvanishingOpen I.subscheme ((Scheme.Modules.pullback I.subschemeι).obj L) v at hy
  rw [Stacks.AlgebraicGeometry.GeneratingSectionsRestrict.nonvanishingOpen_pullbackGlobalSections] at hy
  exact ⟨t, y, hy⟩

end CastelnuovoSurface

end DelPezzo
