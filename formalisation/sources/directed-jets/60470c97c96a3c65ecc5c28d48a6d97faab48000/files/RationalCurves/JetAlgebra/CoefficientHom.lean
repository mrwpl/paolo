import RationalCurves.JetAlgebra.GlobalJetAlgebra
import MiyaokaMori.Paper.S2WeightedJets.Jets.DeformedJetAlgebraFiberAtZero_LinearPieceDual

/-! Actual global Taylor coefficient maps into the jet algebra weight
pieces. A coefficient is linear in a function on the cone over the base.
The pinned coefficient-section naturality holds on arbitrary affine
inclusions, so these local linear maps glue to a genuine sheaf morphism.
This is a coefficient map before quotienting by decomposable jets.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {K : Type u} [Field K] {C : SmoothProjectiveCurve K}
  (Z : Over C.toScheme) [IsAffineHom Z.hom] (s : C.toScheme ⟶ Z.left)
  (hs : s ≫ Z.hom = 𝟙 C.toScheme) (k : ℕ) (q : Fin k)

abbrev coneFunctionSheaf : C.toScheme.Modules :=
  Scheme.QCAlgebra.pushforwardStructureSheaf.obj Z.hom

def coefficientLinear (U : C.toScheme.affineOpens) :
    Γ(coneFunctionSheaf Z,U.1) →ₗ[Γ(C.toScheme,U.1)]
      Γ((jetGradedAlgebra (k := K) Z s hs k).1.part (q.val+1),U.1) where
  toFun b := jetLinearPiece.coeffSection Z s hs k U q b
  map_add' b c := by
    let := relativeJetScheme.sectionsAlgebra Z U.1
    apply jetLinearPiece.jetSection_injective Z s hs k U (q.val+1)
    rw [jetLinearPiece.jetSection_add, jetLinearPiece.jetSection_coeffSection,
      jetLinearPiece.jetSection_coeffSection, jetLinearPiece.jetSection_coeffSection]
    exact BasedJetAlgebra.coeffClass_add (relativeJetScheme.augmentation Z s hs U.1)
      k _ q.isLt b c
  map_smul' a b := by
    let := relativeJetScheme.sectionsAlgebra Z U.1
    apply jetLinearPiece.jetSection_injective Z s hs k U (q.val+1)
    rw [jetLinearPiece.jetSection_smul, jetLinearPiece.jetSection_coeffSection,
      jetLinearPiece.jetSection_coeffSection]
    exact BasedJetAlgebra.coeffClass_smul (relativeJetScheme.augmentation Z s hs U.1)
      k _ q.isLt a b

theorem coefficientLinear_restrict (U V : C.toScheme.affineOpens) (h : V.1 ≤ U.1)
    (b : Γ(coneFunctionSheaf Z,U.1)) :
    ((jetGradedAlgebra (k := K) Z s hs k).1.part (q.val+1)).presheaf.map (homOfLE h).op
        (coefficientLinear Z s hs k q U b) =
      coefficientLinear Z s hs k q V ((coneFunctionSheaf Z).presheaf.map (homOfLE h).op b) :=
  jetLinearPiece.coeffSection_restrict Z s hs k q U V h b

theorem coefficientHom_exists :
    ∃ g : coneFunctionSheaf Z ⟶ (jetGradedAlgebra (k := K) Z s hs k).1.part (q.val+1),
      ∀ (U : C.toScheme.affineOpens) (b : Γ(coneFunctionSheaf Z,U.1)),
        g.app U.1 b = coefficientLinear Z s hs k q U b :=
  exists_hom_of_affine_sectionMaps _ _ (coefficientLinear Z s hs k q)
    (coefficientLinear_restrict Z s hs k q)

def coefficientHom : coneFunctionSheaf Z ⟶
    (jetGradedAlgebra (k := K) Z s hs k).1.part (q.val+1) :=
  Classical.choose (coefficientHom_exists Z s hs k q)

theorem coefficientHom_affine (U : C.toScheme.affineOpens) (b : Γ(coneFunctionSheaf Z,U.1)) :
    (coefficientHom Z s hs k q).app U.1 b = jetLinearPiece.coeffSection Z s hs k U q b :=
  Classical.choose_spec (coefficientHom_exists Z s hs k q) U b

theorem coefficientHom_chart (U : C.toScheme.affineOpens) (b : Γ(coneFunctionSheaf Z,U.1)) :
    letI := relativeJetScheme.sectionsAlgebra Z U.1
    jetLinearPiece.jetSection Z s hs k U (q.val+1) ((coefficientHom Z s hs k q).app U.1 b) =
      BasedJetAlgebra.coeffClass (relativeJetScheme.augmentation Z s hs U.1) k (q.val+1) b := by
  rw [coefficientHom_affine]
  exact jetLinearPiece.jetSection_coeffSection Z s hs k U q b

end
end RationalCurves.JetAlgebra
