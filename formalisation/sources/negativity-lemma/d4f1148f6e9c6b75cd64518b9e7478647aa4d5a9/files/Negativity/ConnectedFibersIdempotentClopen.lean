import Negativity.ConnectedFibersIdempotentLocal
import Mathlib.AlgebraicGeometry.Properties

/-!
A separation of a scheme by two nonempty disjoint opens produces a genuine
nontrivial idempotent in its ring of global sections. This is the sheaf-product
step in the connected-fiber argument.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace Negativity

universe u

theorem exists_nontrivial_idempotent_of_disjoint_open_cover
    (X : Scheme.{u}) (U V : X.Opens)
    (hdisj : U ⊓ V = ⊥) [Nonempty U] [Nonempty V] :
    ∃ e : Γ(X, U ⊔ V), IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1 := by
  let φ : Γ(X, U ⊔ V) ≅ ↧(Γ(X, U) × Γ(X, V)) :=
    (X.sheaf.isProductOfDisjoint U V hdisj).conePointUniqueUpToIso
      (CommRingCat.prodFanIsLimit _ _)
  let ψ := φ.symm.commRingCatIsoToRingEquiv
  refine ⟨ψ (1, 0), ?_, ?_, ?_⟩
  · exact (show IsIdempotentElem ((1 : Γ(X, U)), (0 : Γ(X, V))) by
      simp [IsIdempotentElem]).map ψ.toRingHom
  · intro he
    have hpair : ((1 : Γ(X, U)), (0 : Γ(X, V))) = 0 :=
      ψ.injective (by simpa only [map_zero] using he)
    have hprod : (1 : Γ(X, U)) = 0 := congrArg Prod.fst hpair
    exact one_ne_zero hprod
  · intro he
    have hpair : ((1 : Γ(X, U)), (0 : Γ(X, V))) = 1 :=
      ψ.injective (by simpa only [map_one] using he)
    have hprod : (0 : Γ(X, V)) = 1 := congrArg Prod.snd hpair
    exact zero_ne_one hprod

end Negativity
