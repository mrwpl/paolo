import RationalCurves.AnnihilatorSheaf
import MiyaokaMori.AlgebraicGeometry.Modules.Dual.DualShortExactLocallyFreeDualSheafFunctor

/-! Two adjoint variables of an O-valued pairing. Dualizing an epimorphism
gives a monomorphism without local freeness or surjectivity of global sections. -/

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Pfaffian
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}} {T V F : X.Modules}

theorem transpose_twice (a : T ⟶ dualSheaf V) : transpose (transpose a) = a := by
  refine SheafOfModules.Hom.ext (PresheafOfModules.hom_ext fun A => ?_)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  change transposeSection (transpose a) v = a.app A.unop v
  apply dualSheaf_ext
  intro U h
  apply LinearMap.ext
  intro w
  rw [transpose_eval]
  change dualPair (transposeSection a w) le_rfl (T.res h v) = _
  rw [transpose_eval, V.res_self, res_apply, dualPair_res_left]

theorem precompose (a : T ⟶ dualSheaf V) (g : F ⟶ V) :
    transpose (a ≫ dualSheafMap g) = g ≫ transpose a := by
  refine SheafOfModules.Hom.ext (PresheafOfModules.hom_ext fun A => ?_)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  apply dualSheaf_ext
  intro U h
  apply LinearMap.ext
  intro w
  change dualPair (a.app U w) le_rfl (g.app U (F.res h v)) =
    dualPair (a.app U w) le_rfl (V.res h (g.app A.unop v))
  rw [res_apply]

theorem dual_mono (g : F ⟶ V) [Epi g] : Mono (dualSheafMap g) where
  right_cancellation {T} a b h := by
    have e := congrArg transpose h
    rw [precompose, precompose, cancel_epi] at e
    rw [← transpose_twice a, ← transpose_twice b, e]

end
end RationalCurves.Pfaffian
