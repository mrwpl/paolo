import RationalCurves.PullMonomials

/-! Compose the pullbacks in a square on arbitrary subopens.
The equality of scheme maps is retained in the comparison. -/

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open MiyaokaMori.DualPullback
universe u
namespace RationalCurves.BaseSquare
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 3200

variable {X Y C T : Scheme.{u}} (f : C ⟶ X) (j : T ⟶ C) (l : Y ⟶ X) (g : T ⟶ Y)
  (e : j ≫ f = g ≫ l) (M : X.Modules) {U : X.Opens} {A : C.Opens} {B : T.Opens}

def carry : (Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback f).obj M) ≅
    (Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback l).obj M) :=
  (pullbackComp j f).app M ≪≫ (pullbackCongr e).app M ≪≫ ((pullbackComp g l).app M).symm

theorem two (a : A ≤ f ⁻¹ᵁ U) (b : B ≤ j ⁻¹ᵁ A) (h : B ≤ (j ≫ f) ⁻¹ᵁ U)
    (v : Γ(M,U)) :
    ((pullbackComp j f).app M).inv.app B (pullbackSectionsOn (j ≫ f) M U B h v) =
      pullbackSectionsOn j _ A B b (pullbackSectionsOn f M U A a v) := by
  change ((pullbackComp j f).app M).inv.app B
    (((Scheme.Modules.pullback (j ≫ f)).obj M).res h (Tangent.along (j ≫ f) M U v)) = _
  rw [Pfaffian.res_apply,show ((pullbackComp j f).app M).inv.app ((j ≫ f) ⁻¹ᵁ U)
    (Tangent.along (j ≫ f) M U v) = Tangent.along j _ _ (Tangent.along f M U v) from
      pullbackComp_inv_app_unit j f M U v]
  have z := pullbackSectionsOn_restrict j ((Scheme.Modules.pullback f).obj M)
    h b a le_rfl (Tangent.along f M U v)
  exact (res_self ((Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback f).obj M))
    (pullbackSectionsOn j ((Scheme.Modules.pullback f).obj M) (f ⁻¹ᵁ U) B h (Tangent.along f M U v))).symm.trans z

theorem carry_on (a : A ≤ f ⁻¹ᵁ U) (b : B ≤ j ⁻¹ᵁ A) (c : B ≤ g ⁻¹ᵁ l ⁻¹ᵁ U)
    (v : Γ(M,U)) :
    (carry f j l g e M).hom.app B (pullbackSectionsOn j _ A B b
      (pullbackSectionsOn f M U A a v)) =
        pullbackSectionsOn g _ (l ⁻¹ᵁ U) B c (Tangent.along l M U v) := by
  have h : B ≤ (j ≫ f) ⁻¹ᵁ U := b.trans (Scheme.Hom.preimage_mono j a)
  rw [← two f j M a b h]
  change ((pullbackComp g l).app M).inv.app B
    (((pullbackCongr e).app M).hom.app B
      (((pullbackComp j f).app M).hom.app B
        (((pullbackComp j f).app M).inv.app B _))) = _
  rw [modIso_hom_app_inv_app]
  refine (congrArg (((pullbackComp g l).app M).inv.app B)
    (pullbackCongr_hom_app_pullbackSectionsOn e M U B h c v)).trans ?_
  refine (two l g M le_rfl c c v).trans ?_
  have hunit : pullbackSectionsOn l M U (l ⁻¹ᵁ U) le_rfl v = Tangent.along l M U v :=
    res_self _ _
  rw [hunit]

end
end RationalCurves.BaseSquare
