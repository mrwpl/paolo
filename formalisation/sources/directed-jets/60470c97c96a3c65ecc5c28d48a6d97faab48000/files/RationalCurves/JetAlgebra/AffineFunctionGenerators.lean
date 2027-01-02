import RationalCurves.JetAlgebra.PushoutGenerators
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! Generator transport through an actual affine scheme base-change square.
The source of the ring pushout is Mathlib's affine-open theorem, which
requires no flatness. The maps are the actual scheme appLE morphisms. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u v
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

theorem affine_baseChange_adjoin {X Y S T : Scheme.{u}} {α : Type v}
    {f : T ⟶ S} {g : Y ⟶ X} {iX : X ⟶ S} {iY : Y ⟶ T}
    (H : IsPullback g iY iX f) {US : S.Opens} {UT : T.Opens} {UX : X.Opens} {UY : Y.Opens}
    (hUST : UT ≤ f ⁻¹ᵁ US) (hUSX : UX ≤ iX ⁻¹ᵁ US)
    (hUY : UY = g ⁻¹ᵁ UX ⊓ iY ⁻¹ᵁ UT)
    (hUS : IsAffineOpen US) (hUT : IsAffineOpen UT) (hUX : IsAffineOpen UX)
    (a : α → Γ(X,UX))
    (ha : letI : Algebra Γ(S,US) Γ(X,UX) := (iX.appLE US UX hUSX).hom.toAlgebra
      Algebra.adjoin Γ(S,US) (Set.range a) = ⊤) :
    letI : Algebra Γ(T,UT) Γ(Y,UY) :=
      (iY.appLE UT UY (by rw [hUY]; exact inf_le_right)).hom.toAlgebra
    Algebra.adjoin Γ(T,UT)
      (Set.range (fun j => (g.appLE UX UY (by rw [hUY]; exact inf_le_left)).hom (a j))) = ⊤ := by
  letI : Algebra Γ(S,US) Γ(X,UX) := (iX.appLE US UX hUSX).hom.toAlgebra
  letI : Algebra Γ(S,US) Γ(T,UT) := (f.appLE US UT hUST).hom.toAlgebra
  letI : Algebra Γ(T,UT) Γ(Y,UY) :=
    (iY.appLE UT UY (by rw [hUY]; exact inf_le_right)).hom.toAlgebra
  have hi := isIso_pushoutSection_of_isAffineOpen H hUST hUSX hUY hUS hUT hUX
  have hP := (isIso_pushoutSection_iff H hUST hUSX hUY).mp hi
  exact adjoin_generators_of_pushout
    (R := Γ(S,US)) (S := Γ(X,UX)) (T := Γ(T,UT)) (P := Γ(Y,UY))
    (g.appLE UX UY (by rw [hUY]; exact inf_le_left)).hom hP a ha

end
end RationalCurves.JetAlgebra
