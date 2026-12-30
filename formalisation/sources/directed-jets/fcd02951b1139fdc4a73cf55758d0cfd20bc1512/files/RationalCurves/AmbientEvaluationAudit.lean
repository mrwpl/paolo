import RationalCurves.PushAmbient

/-! Check the comparison on the entire base of any map f,
including over the complement of the regular locus. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

theorem ambient_direct_image {X C : Scheme.{u}} [IsIntegral C] (f : C ⟶ X)
    (L : X.Modules) [L.IsLineBundle] (r k : ℕ) [NeZero k] (hk : 2 ≤ k)
    (ℓ : ℕ) (hl : 0 < ℓ) :
    let S := Scheme.weightedSymAlgebra
      (fun _ : Fin k => copies ((Scheme.Modules.pullback f).obj L) (r+1))
    let m := ℓ * k.factorial
    Nonempty ((Scheme.Modules.pullback f).obj
        ((Weights.jet k).weightedSheaf (copies L (r+1)) (r+1) m) ≅
      (Scheme.Modules.pushforward (Scheme.relativeProj S).hom).obj
        (Scheme.relativeProj.twist S (m : ℤ))) :=
  ⟨Ambient.identify L k (r+1) _ f ≪≫ Ambient.piece_direct _ k (r+1)
    (ℓ*k.factorial) hk (dvd_mul_left _ _) (Nat.mul_pos hl (Nat.factorial_pos _))⟩

#check @ambient_direct_image
#check @ProjectiveSections.adjoint
#check @Ambient.comparison_iso
#print axioms ambient_direct_image
#print axioms ProjectiveSections.unit_bijective
#print axioms ProjectiveSections.app_bijective
#print axioms ProjectiveSections.restrict_bijective
#print axioms ProjectiveSections.grading_bijective
#print axioms ProjectiveSections.local_bijective
#print axioms ProjectiveSections.target
#print axioms ProjectiveSections.compare
#print axioms ProjectiveSections.adjoint
#print axioms ProjectiveSections.compare_eval
#print axioms ProjectiveSections.compare_bijective
#print axioms BasisIso.local_iso
#print axioms Ambient.comparison_iso
#print axioms Ambient.piece_direct

end
end RationalCurves
