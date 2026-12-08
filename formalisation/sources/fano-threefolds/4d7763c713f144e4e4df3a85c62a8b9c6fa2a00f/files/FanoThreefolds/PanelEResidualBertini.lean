import FanoThreefolds.PanelEResidualGeneration
import FanoThreefolds.PanelEProjectedSystems

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.NonvanishingOpen (nonvanishingOpen)
open Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections (globalSectionsModule morphismOfGeneratingSections)
open MMP.Threefold.Bridges (systemSection systemSection_apply coefficientSpace coefficientPoint)

universe u
namespace FanoThreefolds.PanelE

attribute [local instance] globalSectionsModule recognitionDivisorInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

/-- A linear system on a Cohen--Macaulay integral surface has an integral
original-field member if it generates off closed points and has two-dimensional
image there. Both the Cartier divisor and its integrality live on the full surface. -/
theorem exists_integralResidualMember_of_surfaceImage
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {S : Scheme.{u}}
    [S.Over (Spec (.of k))] [IsVariety k (S ↘ Spec (.of k))]
    (ds : topologicalKrullDim S = 2) (cm : IsCohenMacaulay S)
    (M : S.Modules) [Stacks.Ample.IsInvertibleModule S M] {n : ℕ}
    (v : Fin (n+1) → Γ(M,⊤)) (U : S.Opens) (openNe : (U : Set S).Nonempty)
    (outside : ∀ x : S, x ∉ U → IsClosed ({x} : Set S)) :
    letI : U.toScheme.Over (Spec (.of k)) := ⟨U.ι ≫ S ↘ Spec (.of k)⟩
    let L := (Scheme.Modules.pullback U.ι).obj M
    letI := isInvertible_pullbackObj U.ι M
    let b i := pullbackGlobalSections U.ι M (v i)
    ∀ free : ⨆ c : Fin (n+1) → k, nonvanishingOpen U.toScheme L (systemSection b c) = ⊤,
      2 ≤ topologicalKrullDim (Set.range
        (morphismOfGeneratingSections k (Fin (n+1) → k) L (systemSection b) free)) →
      ∃ c : Fin (n+1) → k, systemSection v c ≠ 0 ∧ IsIntegral (zeroScheme S M (systemSection v c)).subscheme := by
  classical
  let p := S ↘ Spec (.of k)
  letI : IsIntegral S := (inferInstance : IsVariety k p).toIsIntegral
  letI : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian p
  letI : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace p
  letI : IsNoetherian S := {}
  letI : U.toScheme.Over (Spec (.of k)) := ⟨U.ι ≫ p⟩
  letI : Nonempty U.toScheme := ⟨⟨_,openNe.choose_spec⟩⟩
  letI : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  letI : IsVariety k (U.toScheme ↘ Spec (.of k)) :=
    (show IsVariety k (U.ι ≫ p) from { toIsIntegral := inferInstance })
  let L := (Scheme.Modules.pullback U.ι).obj M
  letI : Stacks.Ample.IsInvertibleModule U.toScheme L := isInvertible_pullbackObj U.ι M
  let b (i : Fin (n+1)) := pullbackGlobalSections U.ι M (v i)
  dsimp only
  intro free dim
  let r := Stacks.AlgebraicGeometry.GeneratingSectionsRestrict.pullbackSectionsₗ k U.ι M
    (rfl : U.ι ≫ p = U.toScheme ↘ Spec (.of k))
  have natural (c : Fin (n+1) → k) :
      pullbackGlobalSections U.ι M (systemSection v c) = systemSection b c := by
    change r (systemSection v c) = systemSection b c
    simp only [systemSection_apply, map_sum, map_smul]
    rfl
  letI : Nonempty (coefficientSpace k n) := ⟨coefficientPoint 0⟩
  obtain ⟨O,dense,good⟩ := (MMP.Threefold.Bridges.exists_dense_open_geometricallyIntegral_zeroScheme b free dim).1
  obtain ⟨x,hx⟩ := dense.nonempty
  obtain ⟨_,⟨Q,rfl⟩,hxQ,sub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx O.isOpen
  have qne : Q ≠ 0 := fun eq => (PrimeSpectrum.mem_basicOpen Q x).mp hxQ (eq ▸ Ideal.zero_mem _)
  have small : LinearMap.ker (systemSection (k := k) b) ≠ ⊤ := by
    intro all
    let y := Classical.choice (inferInstance : Nonempty U.toScheme)
    obtain ⟨c,h⟩ := Opens.mem_iSup.mp (free.symm ▸ (show y ∈ (⊤ : U.toScheme.Opens) from trivial))
    have mem : c ∈ LinearMap.ker (systemSection (k := k) b) := all ▸ Submodule.mem_top
    have hv := (Stacks.NonvanishingSpelling.mem_nonvanishingOpen_iff _ L _ y).1 h
    rw [LinearMap.mem_ker.mp mem, map_zero] at hv
    exact hv (Submodule.zero_mem _)
  obtain ⟨c,hQ,nz⟩ := fixedReducedPair_coefficientAvoidance Q qne
    (fun _ : Unit => LinearMap.ker (systemSection (k := k) b)) (fun _ => small)
  have hO : coefficientPoint c ∈ O := sub (show Q ∉ RingHom.ker (MvPolynomial.eval c) from
    fun zero => hQ (RingHom.mem_ker.mp zero))
  have nonzero : systemSection v c ≠ 0 := by
    intro zero
    apply nz () (LinearMap.mem_ker.mpr ?_)
    rw [← natural, zero]
    exact map_zero r
  let C := zeroScheme S M (systemSection v c)
  let CU := C.comap U.ι
  have ident : CU = zeroScheme U.toScheme L (systemSection b c) :=
    (Stacks.Divisors.zeroScheme_pullback U.ι M _).symm.trans (congrArg (zeroScheme U.toScheme L) (natural c))
  letI : IsIntegral CU.subscheme := ident ▸ (good c hO).2
  let e := C.comapIso U.ι
  let j := e.hom ≫ pullback.snd U.ι C.subschemeι
  letI : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (e.hom ≫ pullback.snd U.ι C.subschemeι))
  letI : IsIntegral j.opensRange.toScheme := IsIntegral.of_isIso j.isoOpensRange.hom
  have jr : Set.range j = C.subschemeι ⁻¹' Set.range U.ι :=
    (e.hom.surjective.range_comp (pullback.snd U.ι C.subschemeι)).trans (Scheme.Pullback.range_snd U.ι C.subschemeι)
  have rel : RelativeDimension p 2 := (relativeDimension_iff_forall_topologicalKrullDimAt p 2).2 fun x =>
    (topologicalKrullDimAt_eq_fiber_of_subsingleton p x).symm.trans
      ((topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k S p x).symm.trans ds)
  refine ⟨c,nonzero,cartier_integral_of_integral_open p 0 rel cm C
    (isEffectiveCartierDivisor_zeroScheme_of_ne_zero M _ nonzero) j.opensRange ?_⟩
  intro z hz
  have notIn : C.subschemeι z ∉ U := by
    intro mem
    apply hz
    change z ∈ Set.range j
    rw [jr]
    exact ⟨⟨_,mem⟩,rfl⟩
  have closed := (outside _ notIn).preimage C.subschemeι.continuous
  have eq : C.subschemeι ⁻¹' ({C.subschemeι z} : Set S) = {z} := by
    ext y; exact C.subschemeι.isClosedEmbedding.injective.eq_iff
  exact eq ▸ closed
end FanoThreefolds.PanelE
