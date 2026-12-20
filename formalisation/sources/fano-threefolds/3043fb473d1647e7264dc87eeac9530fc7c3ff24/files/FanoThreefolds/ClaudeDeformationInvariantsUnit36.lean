import StacksFrontier.AlgebraicGeometry.Perfect.ProperFlatDegreeZeroFibres

/-!
# Unit 36: fibre cohomology at field-valued points and openness of vanishing loci

For a proper flat family `(π, ℱ)` (Stacks 0BDN hypotheses) the Betti function
`x ↦ dim H^j(Y_x, ℱ_x)` computed at the image of a field-valued point `p : Spec K ⟶ T` is the
dimension of the cohomology of the pullback of `ℱ` to *any* cartesian fibre over `p`
(in particular the actual `pullback π p`). The locus where it vanishes is open
(upper semicontinuity, Stacks 0BDN).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
universe u
namespace FanoThreefolds.PanelF.Claude20261208

/-- Betti number at the image of a field-valued point = cohomology of the cartesian fibre. -/
theorem fibreBetti_fieldPoint₃₆ {Y T : Scheme.{u}} {π : Y ⟶ T} {F : Y.Modules}
    (h : FibreBetti.IsFlatFamily π F) {K : Type u} [Field K] (p : Spec (.of K) ⟶ T)
    {Yp : Scheme.{u}} (πp : Yp ⟶ Spec (.of K)) (ιp : Yp ⟶ Y)
    (hsq : IsPullback ιp πp π p) (j : ℕ) (pt : Spec (.of K)) :
    FibreBetti.fibreBetti π F j (p.base pt) =
      Module.finrank K (cohomologyOverField K πp ((Scheme.Modules.pullback ιp).obj F) j) := by
  have hpb := congrFun (FibreBetti.fibreBetti_pullback hsq h (j : ℤ)) pt
  simp only [Function.comp_apply] at hpb
  rw [← hpb, FibreBetti.fibreBetti_eq_derivedFiberBetti (FibreBetti.isFlatFamily_pullback hsq h)]
  exact DerivedFibreOverField.derivedFiberBetti_derivedPushforwardModule K πp
    ((Scheme.Modules.pullback ιp).obj F) _ j pt

/-- The vanishing locus of a Betti function is open. -/
theorem exists_open_fibreBetti_eq_zero₃₆ {Y T : Scheme.{u}} {π : Y ⟶ T} {F : Y.Modules}
    (h : FibreBetti.IsFlatFamily π F) (j : ℕ) (x : T)
    (h0 : FibreBetti.fibreBetti π F j x = 0) :
    ∃ U : Set T, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, FibreBetti.fibreBetti π F j y = 0 := by
  have := h.isProper
  have := h.isFinitePresentation
  have usc := (FibreBetti.fibreBetti_baseChange_upperSemicontinuous_isLocallyConstructible π
    h.finitePresentation F h.isFlatOver j).2.1
  have ev := usc x 1 (show FibreBetti.fibreBetti π F j x < 1 by rw [h0]; exact zero_lt_one)
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.mp ev
  exact ⟨U, hUo, hxU, fun y hy => Nat.lt_one_iff.mp (hU y hy)⟩

/-- Invertible modules on a flat proper finitely presented family form flat families. -/
theorem isFlatFamily_of_isInvertible₃₆ {Y T : Scheme.{u}} (π : Y ⟶ T) [Flat π] [IsProper π]
    (hfp : FinitePresentation π) (L : Y.Modules)
    (hL : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L) :
    FibreBetti.IsFlatFamily π L := by
  obtain ⟨h1, h2⟩ :=
    ProperFlatFibreEulerCharacteristic.isFinitePresentation_and_isFlatOver_of_isInvertible π L hL
  exact ⟨hfp, inferInstance, h1, h2⟩

/-- A proper morphism locally of finite presentation is of finite presentation. -/
theorem finitePresentation_of_isProper₃₆ {Y T : Scheme.{u}} (π : Y ⟶ T) [IsProper π]
    [LocallyOfFinitePresentation π] : FinitePresentation π :=
  FinitePresentation.mk inferInstance inferInstance inferInstance

end FanoThreefolds.PanelF.Claude20261208
