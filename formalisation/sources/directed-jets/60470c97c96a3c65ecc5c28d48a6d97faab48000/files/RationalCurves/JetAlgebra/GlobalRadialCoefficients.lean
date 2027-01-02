import RationalCurves.JetAlgebra.JetSectionRestriction

/-! Global monomial-coefficient maps of the actual radial evaluation.
Taking one coefficient gives a compatible affine linear map even before
assembling the full graded quotient. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)
  (k b m : ℕ) (d : Fin b →₀ ℕ)

def fullRadialMonomialLinear (V : C.toScheme.affineOpens) :
    Γ((fullJetAlgebra X C f k).part m,V.1) →ₗ[Γ(C.toScheme,V.1)]
      Γ((SheafOfModules.unit C.toScheme.ringCatSheaf : C.toScheme.Modules),V.1) :=
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  { toFun x := (show Γ((SheafOfModules.unit C.toScheme.ringCatSheaf : C.toScheme.Modules),V.1) from
      (MvPolynomial.coeff (R := Γ(C.toScheme,V.1)) d (fullRadialJetEval X C f V k b
      (jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
        (fullConeSection_over X C f) k V m x)) : Γ(C.toScheme,V.1)))
    map_add' x y := by
      change MvPolynomial.coeff d (fullRadialJetEval X C f V k b
        (jetLinearPiece.jetSection _ _ _ _ _ _ (x+y))) = _ + _
      rw [jetLinearPiece.jetSection_add,map_add,MvPolynomial.coeff_add]
    map_smul' r x := by
      change MvPolynomial.coeff d (fullRadialJetEval X C f V k b
        (jetLinearPiece.jetSection _ _ _ _ _ _ (r • x))) =
        r * MvPolynomial.coeff d (fullRadialJetEval X C f V k b
          (jetLinearPiece.jetSection _ _ _ _ _ _ x))
      rw [jetLinearPiece.jetSection_smul,map_mul,AlgHom.commutes]
      exact MvPolynomial.coeff_C_mul _ _ _ }

theorem fullRadialMonomialLinear_restrict (V W : C.toScheme.affineOpens) (h : W.1 ≤ V.1)
    (x : Γ((fullJetAlgebra X C f k).part m,V.1)) :
    (C.toScheme.presheaf.map (homOfLE h).op).hom
      (fullRadialMonomialLinear X C f k b m d V x) =
      fullRadialMonomialLinear X C f k b m d W (((fullJetAlgebra X C f k).part m).res h x) := by
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) W.1
  change (C.toScheme.presheaf.map (homOfLE h).op).hom
      (MvPolynomial.coeff d (fullRadialJetEval X C f V k b
        (jetLinearPiece.jetSection _ _ _ _ _ _ x))) =
    MvPolynomial.coeff d (fullRadialJetEval X C f W k b
      (jetLinearPiece.jetSection _ _ _ _ _ _ (((fullJetAlgebra X C f k).part m).res h x)))
  have e := RingHom.congr_fun (fullRadialJetEval_restrict X C f V W h k b)
    (jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
      (fullConeSection_over X C f) k V m x)
  have ec := congrArg (MvPolynomial.coeff d) e
  rw [RingHom.comp_apply,RingHom.comp_apply,fullJetSection_restrict,MvPolynomial.coeff_map] at ec
  exact ec.symm

theorem fullRadialMonomialHom_exists :
    ∃ g : (fullJetAlgebra X C f k).part m ⟶ SheafOfModules.unit C.toScheme.ringCatSheaf,
      ∀ (V : C.toScheme.affineOpens) (x : Γ((fullJetAlgebra X C f k).part m,V.1)),
        g.app V.1 x = fullRadialMonomialLinear X C f k b m d V x :=
  exists_hom_of_affine_sectionMaps _ _ (fullRadialMonomialLinear X C f k b m d)
    (fullRadialMonomialLinear_restrict X C f k b m d)

def fullRadialMonomialHom :
    (fullJetAlgebra X C f k).part m ⟶ SheafOfModules.unit C.toScheme.ringCatSheaf :=
  Classical.choose (fullRadialMonomialHom_exists X C f k b m d)

theorem fullRadialMonomialHom_affine (V : C.toScheme.affineOpens)
    (x : Γ((fullJetAlgebra X C f k).part m,V.1)) :
    (fullRadialMonomialHom X C f k b m d).app V.1 x =
      fullRadialMonomialLinear X C f k b m d V x :=
  Classical.choose_spec (fullRadialMonomialHom_exists X C f k b m d) V x

end
end RationalCurves.JetAlgebra
