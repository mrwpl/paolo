import MiyaokaMori.Paper.S3PositiveLine.Realization.ProjectivizationMinors
import MiyaokaMori.AlgebraicGeometry.Modules.LocallyFree.FiberPolynomialExtensionDegreeFiberSectionsPolynomialFrameCoordinateMonomialFrameCoefficient

/-! Read the geometric projectivization minor criterion in an actual
line frame. The two tuples may live in different lines; specified maps
transport their entries into the same framed line. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

theorem scalar_minors_of_projectivization_eq {K : Type u} [Field K]
    {S : Scheme.{u}} [S.Over (Spec (CommRingCat.of K))] {N : ℕ}
    (M M' L : S.Modules) [M.IsLineBundle] [M'.IsLineBundle] [L.IsLineBundle]
    {a : Γ(L,⊤)} (ha : IsFrame L ⊤ a)
    (P : Fin (N+1) → Γ(M,⊤)) (Q : Fin (N+1) → Γ(M',⊤))
    (hP : ∀ s : S, ∃ i, ¬ IsZeroAt (P i) s)
    (hQ : ∀ s : S, ∃ i, ¬ IsZeroAt (Q i) s)
    (φ : M ⟶ L) (ψ : M' ⟶ L) (x y : Fin (N+1) → Γ(S,⊤))
    (hx : ∀ i, φ.app ⊤ (P i) = x i • a)
    (hy : ∀ i, ψ.app ⊤ (Q i) = y i • a)
    (h : projectivizationMorphism (k := K) M P hP = projectivizationMorphism (k := K) M' Q hQ)
    (i j : Fin (N+1)) : x i * y j = x j * y i := by
  have hm := congrArg (fun s => (Scheme.Modules.tensorMap φ ψ).app ⊤ s)
    (minors_eq_zero_of_projectivizationMorphism_eq M M' P Q hP hQ h i j)
  change (Scheme.Modules.tensorMap φ ψ).app ⊤ (moduleTensorSection (P i) (Q j)) =
    (Scheme.Modules.tensorMap φ ψ).app ⊤ (moduleTensorSection (P j) (Q i)) at hm
  rw [ModuleDualPowerContraction.tensorMap_section,ModuleDualPowerContraction.tensorMap_section,
    hx,hy,hx,hy,moduleTensorSection_smul,moduleTensorSection_smul] at hm
  have hi := ((ha.moduleTensorSection ha) ⊤ le_rfl).1
  rw [res_self] at hi
  exact hi hm

end
end RationalCurves.JetAlgebra
