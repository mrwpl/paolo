import RationalCurves.JetAlgebra.GlobalRadialWeightMaps
import MiyaokaMori.AlgebraicGeometry.Modules.Basic.BiproductSections

/-! The actual global weight map has the actual radial-evaluation kernel
on frame charts. Surjectivity and coherent ideal-power comparison remain
separate assertions. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)
  (U : X.toScheme.affineOpens) (V : C.toScheme.affineOpens)
  (hf : V.1 ≤ f ⁻¹ᵁ U.1) {a : Γ(fullConeLine X,U.1)} (ha : IsFrame (fullConeLine X) U.1 a)
  (k b m : ℕ)

include hf ha in
theorem fullRadialWeightMap_zero_iff (x : Γ((fullJetAlgebra X C f k).part m,V.1)) :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    (fullRadialWeightMap X C f k b m).app V.1 x = 0 ↔
      fullRadialJetEval X C f V k b
        (jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
          (fullConeSection_over X C f) k V m x) = 0 := by
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  let P : MvPolynomial (Fin b) Γ(C.toScheme,V.1) := fullRadialJetEval X C f V k b
    (jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
      (fullConeSection_over X C f) k V m x)
  have hP : P.IsWeightedHomogeneous (fun q : Fin b => q.val+1) m :=
    fullRadialJetEval_frame_homogeneous X C f U V hf ha k b m _
      (jetLinearPiece.jetSection_mem_grading _ _ _ _ _ _ x)
  constructor
  · intro hz
    apply MvPolynomial.ext
    intro d
    rw [MvPolynomial.coeff_zero]
    by_cases hd : Finsupp.weight (fun q : Fin b => q.val+1) d = m
    · have e := fullRadialWeightMap_component_affine X C f k b m ⟨d,hd⟩ V x
      rw [hz,map_zero] at e
      change 0 = MvPolynomial.coeff d P at e
      exact e.symm
    · by_contra hn
      exact hd (hP hn)
  · intro hz
    letI := fullRadialWeightFintype b m
    let O : C.toScheme.Modules := SheafOfModules.unit C.toScheme.ringCatSheaf
    let F : weightedMonomials (fun q : Fin b => q.val+1) m → C.toScheme.Modules := fun _ => O
    apply (biproduct_sections_bijective F V.1).injective
    funext d
    change (fullRadialWeightProjection C b m d).app V.1 ((fullRadialWeightMap X C f k b m).app V.1 x) =
      (fullRadialWeightProjection C b m d).app V.1 0
    rw [fullRadialWeightMap_component_affine,map_zero]
    change MvPolynomial.coeff d.1 P = 0
    rw [show P = 0 from hz,MvPolynomial.coeff_zero]

include hf ha in
theorem fullRadialWeightMap_kernel_frame (hbk : b ≤ k)
    (j : Fin ((fullJetData X).N+1)) (u : Γ(C.toScheme,V.1))
    (hu : u * fullCurveSeedValues X C f U V hf ha j = 1)
    (x : Γ((fullJetAlgebra X C f k).part m,V.1)) :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    (fullRadialWeightMap X C f k b m).app V.1 x = 0 ↔
      jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
        (fullConeSection_over X C f) k V m x ∈
          fullAffineHighIdeal X C f U V hf ha k b ⊔ fullAffineRadialIdeal X C f U V hf ha k b := by
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  rw [fullRadialWeightMap_zero_iff X C f U V hf ha k b m]
  rw [← fullAffineHighRadial_kernel X C f U V hf ha k b hbk j u hu]
  exact RingHom.mem_ker.symm

end
end RationalCurves.JetAlgebra
