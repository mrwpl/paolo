import RationalCurves.DirectedPolarization
import MiyaokaMori.AlgebraicGeometry.Modules.Ample.Stacks0892
import MiyaokaMori.AlgebraicGeometry.Modules.Ample.Stacks01pu

/-! The entire factorial polarization with a sufficiently large twist
from the base. First twist the ambient space, then restrict to Y. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Cone.Data.Plot
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000
set_option maxRecDepth 3900

variable {K : Type u} [Field K] {X C : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] {d : Data i} {f : C ⟶ X}
  {n r k : ℕ} (P : d.Plot f n r k) [IsIntegral C] [NeZero k]
  (B : C.Modules) [B.IsLineBundle]

abbrev largeTwist (t : ℕ) := Scheme.Modules.tensor P.ampleOver
  (tensorPow ((Scheme.Modules.pullback P.π).obj B) t)

def restrictTwistIso (t : ℕ) :
    (Scheme.Modules.pullback P.ι).obj
      (Scheme.Modules.tensor (d.polarization f k)
        ((Scheme.Modules.pullback (d.projective f k).hom).obj (tensorPow B t))) ≅
      P.largeTwist B t :=
  pullbackTensorIso P.ι _ _ ≪≫
    tensorCongrRightIso _ ((pullbackComp P.ι (d.projective f k).hom).app _ ≪≫
      pullbackTensorPowIso P.π B t)

theorem eventually_ample (hB : IsAmple B) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀, IsAmple (P.largeTwist B t) := by
  obtain ⟨t₀,ht⟩ := exists_isAmple_tensor_pullback_tensorPow (d.projective f k).hom
    (d.polarization f k) B (d.relative_ample f k) hB
  exact ⟨t₀,fun t h => IsAmple.of_iso (P.restrictTwistIso B t)
    (IsAmple.pullback_of_isClosedImmersion P.ι _ (ht t h))⟩

end
end RationalCurves.Cone.Data.Plot
