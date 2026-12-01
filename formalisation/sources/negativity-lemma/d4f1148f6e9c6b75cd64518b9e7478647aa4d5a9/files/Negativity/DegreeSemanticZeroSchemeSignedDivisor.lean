import StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.TensorSection
import StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.SectionTransport
import StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.SectionRatio

/-! A signed divisor identity for a tensor decomposition of an invertible
sheaf. It applies to the effective Cartier decomposition of a pulled
associated sheaf without requiring its chosen meromorphic frame to match the
chosen tensor isomorphism: the discrepancy is a principal divisor. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

theorem signed_meromorphicWeilDivisor_of_tensorIso
    {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]
    (L M N : C.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible
      C.sheaf.obj C.ringCatSheaf.property L]
    [AlgebraicGeometry.SheafOfModules.IsInvertible
      C.sheaf.obj C.ringCatSheaf.property M]
    [AlgebraicGeometry.SheafOfModules.IsInvertible
      C.sheaf.obj C.ringCatSheaf.property N]
    [AlgebraicGeometry.SheafOfModules.IsInvertible
      C.sheaf.obj C.ringCatSheaf.property (Scheme.Modules.tensorObj L M)]
    (e : Scheme.Modules.tensorObj L M ≅ N)
    (s : MeromorphicSection C.sheaf L)
    (t : MeromorphicSection C.sheaf M)
    (u : MeromorphicSection C.sheaf N)
    (hs : IsRegularMeromorphicSection C.sheaf L s)
    (ht : IsRegularMeromorphicSection C.sheaf M t)
    (hu : IsRegularMeromorphicSection C.sheaf N u) :
    ∃ r : (Stacks.Chow.rationalFunctions C)ˣ,
      weilDivisorOfMeromorphicSection C L s hs +
          weilDivisorOfMeromorphicSection C M t ht =
        weilDivisorOfMeromorphicSection C N u hu + principalDivisor C r := by
  letI : L.IsQuasicoherent := isQuasicoherent_of_isInvertible L
  letI : M.IsQuasicoherent := isQuasicoherent_of_isInvertible M
  letI : (Scheme.Modules.tensorObj L M).IsQuasicoherent :=
    isQuasicoherent_of_isInvertible (Scheme.Modules.tensorObj L M)
  let v : MeromorphicSection C.sheaf (Scheme.Modules.tensorObj L M) :=
    tensorMeromorphicSection C L M s t
  have hv : IsRegularMeromorphicSection C.sheaf (Scheme.Modules.tensorObj L M) v := by
    exact isRegularMeromorphicSection_tensorMeromorphicSection C L M s t hs ht
  let w := mapMeromorphicSection (Scheme.Modules.tensorObj L M) N e.hom v
  let hw := isRegularMeromorphicSection_mapMeromorphicSection
    (Scheme.Modules.tensorObj L M) N e v hv
  refine ⟨meromorphicSectionRatio C N w u hw hu, ?_⟩
  calc
    weilDivisorOfMeromorphicSection C L s hs +
        weilDivisorOfMeromorphicSection C M t ht =
      weilDivisorOfMeromorphicSection C (Scheme.Modules.tensorObj L M) v hv := by
        exact (weilDivisorOfMeromorphicSection_tensorMeromorphicSection C L M s t hs ht).symm
    _ = weilDivisorOfMeromorphicSection C N w hw := by
      exact weilDivisorOfMeromorphicSection_mapMeromorphicSection
        (Scheme.Modules.tensorObj L M) N e v hv
    _ = weilDivisorOfMeromorphicSection C N u hu +
        principalDivisor C (meromorphicSectionRatio C N w u hw hu) := by
      exact meromorphicWeilDivisor_eq_add_principalDivisor C N w u hw hu

end Negativity
