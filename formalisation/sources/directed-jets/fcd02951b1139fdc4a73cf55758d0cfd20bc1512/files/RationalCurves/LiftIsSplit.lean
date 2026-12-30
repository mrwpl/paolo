import RationalCurves.GeometricRank
import RationalCurves.LiftRetraction
import RationalCurves.PullbackRetraction
import RationalCurves.SectionsOfLift
import RationalCurves.SplitOnSections
import MiyaokaMori.AlgebraicGeometry.Modules.Coherent.Stacks01y1

/-! On an affine chart where the downstairs subbundle splits, the
inverse image under the relative differential also splits. -/

open AlgebraicGeometry CategoryTheory Opposite AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Tangent
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {X B S W : Scheme.{u}} (t : B ⟶ S) (s : X ⟶ S)
  (p : W ⟶ Limits.pullback t s) [Smooth s] [Smooth p] [Smooth t]
  {V : X.Modules} [V.IsQuasicoherent] {i : V ⟶ fields s} [Mono i]
  {A : W.Opens} {U : X.Opens} {r : ℕ}

theorem fields_ft : (fields s).IsFiniteType := by
  have := Omega_isFiniteType s
  have := isLocallyFree_omega_of_smooth s
  exact isFiniteType_of_iso (dualSheafIsoOld (Omega s)).symm
    (isFiniteType_dual _ inferInstance)

abbrev target := (Scheme.Modules.pullback (right t s p)).obj (fields s)

theorem target_lf : (target t s p).IsLocallyFree := by
  have := fields_lf s
  have := fields_ft s
  exact (isLocallyFree_pullback _ _).1

theorem target_ft : (target t s p).IsFiniteType := by
  have := fields_ft s
  exact isFiniteType_pullback _ _

theorem upstairs_splits (c : Pfaffian.SplitFrame i U r) (hU : IsAffineOpen U)
    (hA : IsAffineOpen A) (a : A ≤ right t s p ⁻¹ᵁ U)
    [Module.Free Γ(W,A) Γ(target t s p,A)] :
    Pfaffian.SplitsOn (incl t s p i) A := by
  have := Omega_isFiniteType s
  have := isLocallyFree_omega_of_smooth s
  have := second_mono t s p i
  have hinc := incl_mono t s p i
  have hval : Mono (incl t s p i).val :=
    @CategoryTheory.Functor.map_mono _ _ _ _ (SheafOfModules.forget _) inferInstance
      _ _ (incl t s p i) hinc
  have := fields_lf (left t s p)
  have := isQuasicoherent_of_isLocallyFree (fields (left t s p))
  have := target_lf t s p
  have := isQuasicoherent_of_isLocallyFree (target t s p)
  have := dRel_epi t s p
  let D : Γ(fields (left t s p),A) →ₗ[Γ(W,A)] Γ(target t s p,A) :=
    ((dRel t s p).val.app (op A)).hom
  have surj : Function.Surjective D :=
    Stacks01y1Aux.surjective_app_of_epi (dRel t s p) hA
  obtain ⟨l,hl⟩ := D.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr surj)
  exact retract_lift D (((Scheme.Modules.pullback (right t s p)).map i).val.app (op A)).hom
    ((incl t s p i).val.app (op A)).hom (projected _ a c le_rfl)
    (projected_retract _ a c le_rfl hU hA)
    (PresheafOfModules.injective_of_mono (incl t s p i).val (op A))
    (section_of_lift t s p i) l hl

end
end RationalCurves.Tangent
