import RationalCurves.BigOpenLine
import MiyaokaMori.AlgebraicGeometry.Varieties.Smooth.Stacks056s
import MiyaokaMori.RingTheory.RegularLocalRing.RegularLocalRingUfd

/-! Expanded test of extension across a codimension-two complement
in the smooth ambient variety, without a factoriality hypothesis. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 3100

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
    [Smooth (Cone.overField K X)] [IsIntegral X]

include K in
theorem unique_extension (U : X.Opens)
    (hη : genericPoint X ∈ U) (h₁ : ∀ x : X, Order.coheight x = 1 → x ∈ U)
    (L : X.Modules) [L.IsLineBundle] (F : X.Modules)
    (φ : (Scheme.Modules.pullback U.ι).obj F ⟶ (Scheme.Modules.pullback U.ι).obj L) :
    ∃! ψ : F ⟶ L, (Scheme.Modules.pullback U.ι).map ψ = φ := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (Cone.overField K X)
  have reg := isRegular_of_smoothOver (k := K) X
    (show Smooth (Cone.overField K X) from inferInstance)
  refine Hartogs.extend (fun x => ?_) ⟨hη,h₁⟩ L φ
  have := reg.isRegularLocalRing_stalk x
  exact IsRegularLocalRing.uniqueFactorizationMonoid _

#check @unique_extension
#print axioms unique_extension
#print axioms Hartogs.clear
#print axioms Hartogs.regular_fraction
#print axioms Hartogs.global
#print axioms Hartogs.in_chart
#print axioms Hartogs.denominator
#print axioms Hartogs.all_denominators
#print axioms Hartogs.regular_germ
#print axioms Hartogs.at_stalk
#print axioms Hartogs.chart
#print axioms Hartogs.Big
#print axioms Hartogs.affine
#print axioms Hartogs.functions
#print axioms Hartogs.line
#print axioms Hartogs.extend

end
end RationalCurves
