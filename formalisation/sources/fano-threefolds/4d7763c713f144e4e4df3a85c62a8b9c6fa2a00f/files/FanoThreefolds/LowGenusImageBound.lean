import FanoThreefolds.LowGenusSectionBounds
import FanoThreefolds.LowGenusIntegralHyperplanes

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.Ample (tensorPowModule tensorPowModuleOneIso)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open ProjectiveSpectrum.Proj (twistingSheaf)

universe u
namespace FanoThreefolds.PanelE.LowGenus

attribute [local instance] recognitionDivisorInvertible

private theorem rankFirstPower {k : Type u} [Field k] {Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) (L : Y.Modules) [Stacks.Ample.IsInvertibleModule Y L] :
    Module.finrank k (cohomologyOverField k p (tensorPowModule Y L 1) 0) =
      Module.finrank k (globalSectionsOverField k p L) :=
  (finrank_cohomologyOverField_eq_of_iso k p (tensorPowModuleOneIso Y L) 0).trans
    (finrank_globalSectionsOverField k p L).symm

/-- The quadratic section bound for the actual integral image, possibly singular.
For a degree-four threefold in projective six-space it gives at most 22 sections. -/
theorem squareSections_le_four_cube_add_six {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {Y : Scheme.{u}} [IsIntegral Y] (p : Y ⟶ Spec (.of k)) [IsProper p]
    (dim : topologicalKrullDim Y = 3) {m : ℕ}
    (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k m)) [IsClosedImmersion i]
    (tri : i ≫ projToSpecCoeff k m = p) (L : Y.Modules) [Stacks.Ample.IsInvertibleModule Y L]
    (ample : Scheme.Modules.IsAmple Y L)
    (pol : (Scheme.Modules.pullback i).obj (twistingSheaf (polyGrading k m) 1) ≅ L) :
    (Module.finrank k (globalSectionsOverField k p (tensorPowModule Y L 2)) : ℤ) ≤
      4 * selfIntersectionNumber k p (𝟙 Y) 3 dim.le L + 6 := by
  obtain ⟨t,ht,rt,hD⟩ := integralEmbeddedSection p dim (by decide : 2 ≤ 3) i tri L pol
  let D := zeroScheme Y L (t.eval (op ⊤))
  let a := D.subschemeι
  let s := a ≫ p
  let G := (Scheme.Modules.pullback a).obj L
  letI : IsIntegral D.subscheme := hD
  letI : IsClosedImmersion a := IsClosedImmersion.instSubschemeι D
  letI : IsProper s := inferInstanceAs (IsProper (D.subschemeι ≫ p))
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj a L
  letI effD : Stacks.Divisors.IsEffectiveCartierDivisor D :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection Y L t).2 rt
  have dD := topologicalKrullDim_subscheme_of_isEffectiveCartierDivisor k p D effD (d := 2) dim
  let lD := (Scheme.Modules.pullbackComp a i).symm.app (twistingSheaf (polyGrading k m) 1) ≪≫
    (Scheme.Modules.pullback a).mapIso pol
  obtain ⟨b,hb,rb,hC⟩ := integralEmbeddedSection s dD (by decide : 2 ≤ 2) (a ≫ i)
    ((Category.assoc ..).trans (congrArg (a ≫ ·) tri)) G lD
  let C := zeroScheme D.subscheme G (b.eval (op ⊤))
  let j := C.subschemeι
  let q := j ≫ s
  let N := (Scheme.Modules.pullback j).obj G
  letI : IsIntegral C.subscheme := hC
  letI : IsClosedImmersion j := IsClosedImmersion.instSubschemeι C
  letI : IsProper q := inferInstanceAs (IsProper (C.subschemeι ≫ s))
  letI : Stacks.Ample.IsInvertibleModule C.subscheme N := isInvertible_pullbackObj j G
  letI effC : Stacks.Divisors.IsEffectiveCartierDivisor C :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection D.subscheme G b).2 rb
  have dC := topologicalKrullDim_subscheme_of_isEffectiveCartierDivisor k s C effC (d := 1) dD
  have first : selfIntersectionNumber k p (𝟙 Y) 3 dim.le L =
      intersectionNumber k p a 2 dD.le (fun _ => L) := by
    change intersectionNumber k p (𝟙 Y) (2 + 1) dim.le (fun _ => L) =
      intersectionNumber k p D.subschemeι 2 dD.le (fun _ => L)
    simpa only [Category.comp_id] using
      intersectionNumber_eq_of_isEffectiveCartierDivisor k p (𝟙 Y) 2 dim.le (fun _ => L)
        D dD.le ((Scheme.Modules.pullbackId Y).app L ≪≫ invertibleSheafIsoZeroSchemeOfIsRegularSection L t rt)
  have second := intersectionNumber_eq_of_isEffectiveCartierDivisor k p a 1 dD.le (fun _ => L)
    C dC.le (invertibleSheafIsoZeroSchemeOfIsRegularSection G b rb)
  let E := (Scheme.Modules.pullback (j ≫ a)).obj L
  letI : Stacks.Ample.IsInvertibleModule C.subscheme E := isInvertible_pullbackObj _ _
  have baseCongr (p₁ p₂ : C.subscheme ⟶ Spec (.of k)) [IsProper p₁] [IsProper p₂]
      (h : p₁ = p₂) : invertibleCurveDegree k p₁ dC.le E = invertibleCurveDegree k p₂ dC.le E := by
    subst p₂
    rfl
  let cutIso : N ≅ E := (Scheme.Modules.pullbackComp j a).app L
  have deg : invertibleCurveDegree k q dC.le N = selfIntersectionNumber k p (𝟙 Y) 3 dim.le L := calc
    invertibleCurveDegree k q dC.le N = invertibleCurveDegree k q dC.le E :=
      invertibleCurveDegree_eq_of_iso k q dC.le (L := N) (L' := E) cutIso
    _ = invertibleCurveDegree k ((j ≫ a) ≫ p) dC.le E := baseCongr _ _ (Category.assoc j a p).symm
    _ = intersectionNumber k p (j ≫ a) 1 dC.le (fun _ => L) :=
      (intersectionNumber_one_eq_invertibleCurveDegree k p (j ≫ a) dC.le L).symm
    _ = _ := second.symm.trans first.symm
  have pos := selfIntersectionNumber_pos k p (𝟙 Y) 3 dim L ample
  have nonneg : 0 ≤ invertibleCurveDegree k q dC.le N := by rw [deg]; exact pos.le
  have C₁ := curvePower_sectionBound q dC N nonneg 1
  have C₂ := curvePower_sectionBound q dC N nonneg 2
  rw [deg] at C₁ C₂
  norm_num only [Nat.cast_one,one_mul,Nat.cast_ofNat] at C₁ C₂
  change (Module.finrank k (cohomologyOverField k q (tensorPowModule C.subscheme N (1 : ℤ)) 0) : ℤ) ≤
    selfIntersectionNumber k p (𝟙 Y) 3 dim.le L + 1 at C₁
  change (Module.finrank k (cohomologyOverField k q (tensorPowModule C.subscheme N (2 : ℤ)) 0) : ℤ) ≤
    2 * selfIntersectionNumber k p (𝟙 Y) 3 dim.le L + 1 at C₂
  rw [rankFirstPower q N] at C₁
  have S₁ : Module.finrank k (globalSectionsOverField k s G) ≤
      Module.finrank k (globalSectionsOverField k q N) + 1 := residualSections_le_restriction_add_one s G _ hb
  have S₂ := sectionRank_regularCut_le s G b rb 2
  have X₂ := sectionRank_regularCut_le p L t rt 2
  change Module.finrank k (cohomologyOverField k s (tensorPowModule D.subscheme G 2) 0) ≤
    Module.finrank k (cohomologyOverField k s (tensorPowModule D.subscheme G 1) 0) +
    Module.finrank k (cohomologyOverField k q (tensorPowModule C.subscheme N 2) 0) at S₂
  change Module.finrank k (cohomologyOverField k p (tensorPowModule Y L 2) 0) ≤
    Module.finrank k (cohomologyOverField k p (tensorPowModule Y L 1) 0) +
    Module.finrank k (cohomologyOverField k s (tensorPowModule D.subscheme G 2) 0) at X₂
  rw [rankFirstPower s G] at S₂
  rw [rankFirstPower p L] at X₂
  have X₁ := sectionRank_le_cube_add_three_of_closedImmersion p dim L i tri pol
  rw [finrank_globalSectionsOverField]
  omega

end FanoThreefolds.PanelE.LowGenus
