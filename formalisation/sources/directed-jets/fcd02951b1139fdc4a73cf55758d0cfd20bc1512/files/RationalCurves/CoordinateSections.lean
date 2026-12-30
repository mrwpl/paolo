import RationalCurves.IndexBlocks

/-! Restriction maps in the graded sections ring on generators. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Ambient
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

variable {C : Scheme.{u}} (L : C.Modules) [L.IsLineBundle] (k r : ℕ)

open Scheme.weightedSymAlgebra MvPolynomial Jets
variable {U A V : C.Opens} {L} {x : Γ(L,U)} {y : Γ(L,V)}
  (h : IsFrame L U x) (a : A ≤ U) (ha : IsAffineOpen A)

theorem variableSection_res (q : Fin k) (j : Fin r) {B : C.Opens} (t : B ≤ A) :
    (algebra L k r).sectionsRestrictHom t (variableSection k r h a q j) =
      variableSection k r h (t.trans a) q j := by
  unfold variableSection genSections algebra
  rw [Scheme.GradedQCAlgebra.sectionsRestrictHom_ofPiece]
  apply congrArg
  change ((Scheme.weightedSymAlgebra (blocks L k r)).part (q.val+1)).res t
    ((genIncl (blocks L k r) q).app A (basis k r h a q j)) = _
  rw [← Pfaffian.res_apply]
  exact congrArg ((genIncl (blocks L k r) q).app B) (dualBlock_res r h a t j)

theorem variableSection_change (g : IsFrame L V y) (b : A ≤ V) (z : Γ(C,A))
    (e : L.res a x = z • L.res b y) (q : Fin k) (j : Fin r) :
    variableSection k r g b q j =
      (algebra L k r).sectionsUnitHom A z * variableSection k r h a q j := by
  have ee : basis k r g b q j = z • basis k r h a q j := dualBlock_change r h g a b z e j
  unfold variableSection
  rw [ee,genSections_smul,smul_def']
  rfl

theorem polynomial_symm_C (z : Γ(C,A)) :
    (localPoly k r h a ha).symm (MvPolynomial.C z) = (algebra L k r).sectionsUnitHom A z :=
  (localPoly k r h a ha).symm_apply_eq.mpr (local_scalar k r h a ha z).symm

theorem polynomial_symm_X (q : Fin k) (j : Fin r) :
    (localPoly k r h a ha).symm (X (q,j)) = variableSection k r h a q j :=
  (localPoly k r h a ha).symm_apply_eq.mpr (local_generator k r h a ha q j).symm

end
end RationalCurves.Ambient
