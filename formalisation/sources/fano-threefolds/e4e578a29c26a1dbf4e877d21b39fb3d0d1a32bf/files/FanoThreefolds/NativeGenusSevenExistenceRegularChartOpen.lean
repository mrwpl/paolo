import FanoThreefolds.NativeGenusSevenExistenceRegularMinor
import FanoThreefolds.NativeGenusSevenExistenceChartMinorPoint
import FanoThreefolds.NativeGenusSevenExistenceMinorOpen

open AlgebraicGeometry CategoryTheory Stacks.ProjectiveChart
open FanoThreefolds.PanelE.Claude20261209.GenusEight.RChart (jacobian)
universe u
namespace FanoThreefolds.PanelE.GenusSeven.Existence
noncomputable section

variable (k : Type u) [Field k]
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem coefficientPoint_at_specialize (L : Fin 7 → Form k) (y : PrimeSpectrum k) :
    coefficientPoint k L y = Spec.map (CommRingCat.ofHom (specialize k L)) y := rfl

/-- A point of a specified pivot of the actual family, over its regular
original-field tuple, belongs to a basic open of one of its Jacobian minors. -/
theorem regular_tuple_hits_chart_minor [IsAlgClosed k] (L : Fin 7 → Form k)
    (reg : Flag.regularRows L) (m : Fin 16) (x : (familyIdeal k).subscheme)
    (hx : x ∈ subschemeChart (familyIdeal k).subschemeι m)
    (atL : project k x = coefficientPoint k L (IsLocalRing.closedPoint k)) :
    ∃ e : Fin 7 ↪ Flag.Vars.{u}, x ∈ minorOpen k m e := by
  let V : (familyIdeal k).subscheme.Opens := subschemeChart (familyIdeal k).subschemeι m
  have hV : IsAffineOpen V := isAffineOpen_subschemeChart (familyIdeal k).subschemeι m
  let d : (Fin 7 ↪ Flag.Vars.{u}) → relativeRing k m := jacobian (relativeRow k m)
  have above : project k x = Spec.map (CommRingCat.ofHom (specialize k L))
      (IsLocalRing.closedPoint k) :=
    atL.trans (coefficientPoint_at_specialize k L (IsLocalRing.closedPoint k))
  change ∃ e : Fin 7 ↪ Flag.Vars.{u}, x ∈ (familyIdeal k).subscheme.basicOpen
    (relativeChart k m (d e))
  exact exists_chart_basicOpen_of_avoiding_primes (A := Coeff k) (K := k)
    (B := relativeRing k m) (X := (familyIdeal k).subscheme) (ι := Fin 7 ↪ Flag.Vars.{u})
    (project k) V hV (relativeChart k m) (chart_structure_map k m) (specialize k L)
    (IsLocalRing.closedPoint k) d (regularTuple_minor_avoids_prime k L reg m) x hx above

end
end FanoThreefolds.PanelE.GenusSeven.Existence
