import RationalCurves.DeterminantOnRegular

/-! Check the determinant of the saturated sheaf, including at points
where the sheaf need not be a subbundle. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4000

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
    [Smooth (Cone.overField K X)] [IsIntegral X] {V : X.Modules} [V.IsCoherent]

theorem distribution_determinant (i : V ⟶ dualSheaf (Omega (Cone.overField K X))) [Mono i]
    (hs : ∀ y : X, Module.IsTorsionFree (X.presheaf.stalk y) ((cokernel i).stalk y))
    {x : X} (hx : x ∈ Pfaffian.regular i) :
    (moduleSheafDual (moduleSheafDual (moduleExteriorPower X V (rankAtStalk V x)))).IsLineBundle ∧
    Nonempty ((Scheme.Modules.pullback (Pfaffian.regular i).ι).obj
        (moduleSheafDual (moduleSheafDual (moduleExteriorPower X V (rankAtStalk V x)))) ≅
      moduleExteriorPower (Pfaffian.regular i).toScheme
        ((Scheme.Modules.pullback (Pfaffian.regular i).ι).obj V) (rankAtStalk V x)) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (Cone.overField K X)
  have := isRegular_of_smoothOver (k := K) X
    (show Smooth (Cone.overField K X) from inferInstance)
  have := Omega_isFiniteType (Cone.overField K X)
  have := isLocallyFree_omega_of_smooth (Cone.overField K X)
  exact ⟨Reflexive.isLine i hs hx,⟨Reflexive.onRegular i hs hx⟩⟩

#check @distribution_determinant
#print axioms distribution_determinant
#print axioms Reflexive.localize
#print axioms Reflexive.split_stalk
#print axioms Reflexive.split_at
#print axioms Reflexive.wedge_split
#print axioms Reflexive.split_rank
#print axioms Reflexive.rank_image
#print axioms Reflexive.retract_line
#print axioms Reflexive.image
#print axioms Reflexive.saturation
#print axioms Reflexive.factors
#print axioms Reflexive.factor
#print axioms Reflexive.composite
#print axioms Reflexive.factor_at
#print axioms Reflexive.iso_on
#print axioms Reflexive.determinant
#print axioms Reflexive.canonical
#print axioms Reflexive.determinant_line
#print axioms Reflexive.canonical_regular
#print axioms Reflexive.precompose
#print axioms Reflexive.dual_iso
#print axioms Reflexive.bidual
#print axioms Reflexive.det
#print axioms Reflexive.factorial
#print axioms Reflexive.toSaturated
#print axioms Reflexive.isLine
#print axioms Reflexive.onRegular

end
end RationalCurves
