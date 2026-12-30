import RationalCurves.TestSchemeInduction
import MiyaokaMori.AlgebraicGeometry.Varieties.Dimension.SchemeDimensionFinite
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Over the algebraically closed ground field the ring of regular
functions on a projective integral scheme has dimension one. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves.Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3600


open scoped AlgebraicGeometry
variable (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]

theorem coherent_unit : (𝟙_ X.Modules).IsCoherent := by
  have hq := unit_isQuasicoherent X
  rw [← unit_eq_tensorUnit X] at hq ⊢
  exact ⟨hq,inferInstance⟩

def scalarMap : K →+* Γ(X,⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ (X ↘ Spec (CommRingCat.of K)).appTop).hom

theorem count_unit [IsAlgClosed K] [IsIntegral X] (hp : IsProjectiveOver K X) :
    count K (𝟙_ X.Modules) = 1 := by
  let O : X.Modules := 𝟙_ X.Modules
  letI : Algebra K Γ(X,⊤) := (scalarMap K (X := X)).toAlgebra
  let e : sheafCohomology X O 0 ≃ₗ[K] Γ(X,⊤) :=
    { (sheafCohomologyZeroEquiv O).toAddEquiv with
      map_smul' := by
        intro r s
        change sheafCohomologyZeroEquiv O (r • s) = r • (show Γ(X,⊤) from sheafCohomologyZeroEquiv O s)
        rw [sheafCohomologyZeroEquiv_smulOver,Algebra.smul_def]
        rfl }
  have : O.IsCoherent := coherent_unit
  have := finite K hp O
  have := Module.Finite.equiv e
  let j : K ≃ₗ[K] Γ(X,⊤) := LinearEquiv.ofBijective
    (Algebra.linearMap K Γ(X,⊤)) IsAlgClosed.algebraMap_bijective_of_isIntegral
  have h := e.trans j.symm
  exact (congrArg (Nat.cast : ℕ → ℤ) h.finrank_eq).trans (by simp)

theorem count_point [IsAlgClosed K] [IsIntegral X] (hp : IsProjectiveOver K X)
    (hd : topologicalKrullDim X = 0) (M : X.Modules) [M.IsLineBundle] : count K M = 1 := by
  have := subsingleton_of_topologicalKrullDim_eq_zero X hd
  obtain ⟨U,hz,t,ht⟩ := exists_frame M (genericPoint X)
  have e : U = ⊤ := top_unique (fun x _ => (Subsingleton.elim (genericPoint X) x) ▸ hz)
  subst U
  exact (count_iso K ht.topTrivialization.symm).trans (count_unit K hp)

end
end RationalCurves.Positivity
