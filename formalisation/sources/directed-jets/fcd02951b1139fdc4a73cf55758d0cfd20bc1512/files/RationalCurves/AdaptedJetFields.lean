import RationalCurves.SeparatePullback
import RationalCurves.SectionPullFrame
import RationalCurves.CoordinateDirections

/-! The chosen directional coordinates pull back to a specific frame
along the seed. Pairing with any pulled differential is linear in
that frame and agrees with the Taylor slope. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules Module
open MiyaokaMori.DualPullback
universe u
namespace RationalCurves.EtaleChart.Coordinates
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 680000
variable {X S Y : Scheme.{u}} {p : X ⟶ S} {s : S ⟶ X} {V : X.Modules}
  {n r : ℕ} {i : V ⟶ dualSheaf (Omega p)} {A : Y.Opens} {U W : X.Opens}
  [ (Omega p).IsLocallyFree ] [ (Omega p).IsFiniteType ]

def probe (i : V ⟶ dualSheaf (Omega p)) (g : Y ⟶ X)
    (h : A ≤ g ⁻¹ᵁ U) (v : Γ(Omega p,U)) :
    Γ((Scheme.Modules.pullback g).obj V,A) →ₗ[Γ(Y,A)] Γ(Y,A) :=
  (Tangent.test g h v).comp (((Scheme.Modules.pullback g).map i).val.app (Opposite.op A)).hom

theorem probe_value (g : Y ⟶ X) (h : A ≤ g ⁻¹ᵁ U) (v : Γ(Omega p,U)) (b : Γ(V,U)) :
    probe i g h v (pullbackSectionsOn g V U A h b) =
      g.appLE U A h (Pfaffian.pair i v b) := by
  change Tangent.test g h v
    (((Scheme.Modules.pullback g).map i).app A (pullbackSectionsOn g V U A h b)) = _
  rw [Tangent.pull_map, Tangent.test_along]
  rfl

theorem probe_res (g : Y ⟶ X) (h : A ≤ g ⁻¹ᵁ U) (a : W ≤ U) (b : A ≤ g ⁻¹ᵁ W)
    (v : Γ(Omega p,U)) :
    probe i g h v = probe i g b ((Omega p).res a v) := by
  have hr : pullbackSectionsOn g (Omega p) U A h v =
      pullbackSectionsOn g (Omega p) W A b ((Omega p).res a v) := by
    have e := pullbackSectionsOn_restrict g (Omega p) h b a le_rfl v
    exact (res_self _ _).symm.trans e
  unfold probe Tangent.test
  rw [hr]

theorem probe_mul (g : Y ⟶ X) (h : A ≤ g ⁻¹ᵁ U) (z : Γ(X,U)) (v : Γ(Omega p,U)) :
    probe i g h (z • v) = (g.appLE U A h).hom z • probe i g h v := by
  ext b
  exact (Tangent.evaluate g h (((Scheme.Modules.pullback g).map i).app A b)).map_smulₛₗ z v

variable (c : Coordinates p s i n r) (l : Y ⟶ S)

def seedFrame : BundleFrame ((Scheme.Modules.pullback (l ≫ s)).obj V)
    (l ⁻¹ᵁ c.base) (Fin r) :=
  ((c.vectors.fields.rebase c.directions).pullFrame (l ≫ s)).restrict
    (Scheme.Hom.preimage_mono l c.section_mem)

theorem seedFrame_apply (h : A ≤ l ⁻¹ᵁ c.base) (a : Fin r) :
    (c.seedFrame l).basis A h a =
      pullbackSectionsOn (l ≫ s) V c.domain A (h.trans
        (Scheme.Hom.preimage_mono l c.section_mem)) (c.directions a) :=
  c.vectors.fields.rebase_pull _ _ _ _

theorem frame_slope (h : A ≤ l ⁻¹ᵁ c.base) (x : Γ(X,c.domain)) (a : Fin r) :
    probe i (l ≫ s) (h.trans (Scheme.Hom.preimage_mono l c.section_mem))
      (Tangent.d p x) ((c.seedFrame l).basis A h a) =
        (l.appLE c.base A h).hom (c.slope a x) := by
  rw [c.seedFrame_apply,probe_value,← c.pair_slope]
  exact (ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE l s _ _ _
    c.section_mem h) _).symm

end
end RationalCurves.EtaleChart.Coordinates
