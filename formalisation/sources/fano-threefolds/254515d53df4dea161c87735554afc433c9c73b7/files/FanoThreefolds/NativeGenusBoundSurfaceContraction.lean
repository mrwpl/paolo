import FanoThreefolds.NativeGenusBoundMixedRestriction
import FanoThreefolds.PanelEPointFiniteBase
import MMP.AlgebraicGeometry.Intersection.PullbackAmpleIntersectionNumbers
import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.GenericallyFiniteDominant

open AlgebraicGeometry CategoryTheory Opposite
open DelPezzo (surfacePicardForm surfacePicardForm_picardClass surfacePicardForm_comm)
open Stacks.Picard (schemePullbackClassHom)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Point

attribute [local instance] recognitionDivisorInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {S X Y : Scheme.{u}}

private theorem pullback_nonneg_curve (s : S ⟶ Spec (.of k)) [IsProper s]
    (q : X ⟶ Spec (.of k)) [IsProper q] (f : S ⟶ X) (tri : f ≫ q = s)
    (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] (amp : Scheme.Modules.IsAmple X L)
    (D : S.IdealSheafData) (dim : topologicalKrullDim D.subscheme ≤ 1) :
    letI := isInvertible_pullbackObj f L
    0 ≤ intersectionNumber k s D.subschemeι 1 dim (fun _ => (Scheme.Modules.pullback f).obj L) := by
  letI := isInvertible_pullbackObj f L
  rw [intersectionNumber_eq_sum_dimComponents k s D.subschemeι 1 dim]
  refine finsum_nonneg fun W => mul_nonneg (Int.natCast_nonneg _) ?_
  letI := W.2.1
  exact MMP.Fourfold.intersectionNumber_pullback_nonneg_of_isAmple k s q f tri L
    ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X L).mp amp) W.1.subschemeι 1 W.2.2.2

/-- A line with a nonzero section pairs nonnegatively with an ample
pullback on an integral proper surface. The cut may be reducible or
nonreduced, and includes the case of a nowhere vanishing section. -/
theorem effective_pullback_nonneg [IsIntegral S]
    (s : S ⟶ Spec (.of k)) [IsProper s] (dim : topologicalKrullDim S = 2)
    (M : S.Modules) [Stacks.Ample.IsInvertibleModule S M] (t : Γ(M, ⊤)) (nz : t ≠ 0)
    (q : X ⟶ Spec (.of k)) [IsProper q] (f : S ⟶ X) (tri : f ≫ q = s)
    (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] (amp : Scheme.Modules.IsAmple X L) :
    0 ≤ surfacePicardForm s dim.le (pointLineClass M)
      (schemePullbackClassHom f (pointLineClass L)) := by
  let P := (Scheme.Modules.pullback f).obj L
  letI := isInvertible_pullbackObj f L
  letI := DelPezzo.invertible_pair M P
  let a := Stacks.SheafOfModules.sectionsOfTop M t
  have reg := isRegularSection_of_eval_top_ne_zero M a
    ((Stacks.SheafOfModules.sectionsOfTop_eval_top M t).trans_ne nz)
  let D := zeroScheme S M (a.eval (op ⊤))
  letI : Stacks.Divisors.IsEffectiveCartierDivisor D :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection S M a).mpr reg
  have small : topologicalKrullDim D.subscheme ≤ 1 :=
    topologicalKrullDim_subscheme_le_of_isEffectiveCartierDivisor_of_isProper k s (𝟙 S) 1 dim.le D
  let e : M ≅ Stacks.Divisors.divisorSheaf D := invertibleSheafIsoZeroSchemeOfIsRegularSection M a reg
  have cut := intersectionNumber_eq_of_isEffectiveCartierDivisor k s (𝟙 S) 1 dim.le ![M,P] D
    small ((Scheme.Modules.pullbackId S).app M ≪≫ e)
  have eq : schemePullbackClassHom f (pointLineClass L) = pointLineClass P :=
    DelPezzo.CubicPicard.pullbackClass_of_iso f L P _ _ (Iso.refl _)
  rw [eq]
  refine (pullback_nonneg_curve s q f tri L amp D small).trans_eq (Eq.symm ?_)
  refine (surfacePicardForm_picardClass s dim.le M P).trans ?_
  refine Eq.trans (b := intersectionNumber k s D.subschemeι 1 small
    (fun j : Fin 1 => (![M,P] : Fin 2 → S.Modules) j.succ))
      (by simpa only [DelPezzo.surfacePair, Category.comp_id] using! cut) ?_
  exact intersectionNumber_congr_family k s D.subschemeι 1 small (M := fun _ => P)
    (funext fun i => by fin_cases i <;> rfl)

theorem pullback_surface_square (s : S ⟶ Spec (.of k)) [IsProper s]
    (dim : topologicalKrullDim S = 2) (f : S ⟶ X)
    (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] :
    letI := isInvertible_pullbackObj f L
    let a := schemePullbackClassHom f (pointLineClass L)
    surfacePicardForm s dim.le a a =
      intersectionNumber k s (𝟙 S) 2 dim.le (fun _ => (Scheme.Modules.pullback f).obj L) := by
  let P := (Scheme.Modules.pullback f).obj L
  letI := isInvertible_pullbackObj f L
  letI := DelPezzo.invertible_pair P P
  have eq : schemePullbackClassHom f (pointLineClass L) = pointLineClass P :=
    DelPezzo.CubicPicard.pullbackClass_of_iso f L P _ _ (Iso.refl _)
  dsimp only
  rw [eq]
  exact (surfacePicardForm_picardClass s dim.le P P).trans
    (intersectionNumber_congr_family k s (𝟙 S) 2 dim.le (L := ![P,P]) (M := fun _ => P)
      (funext fun i => by fin_cases i <;> rfl))

theorem square_zero_of_image_small [IsIntegral S]
    (s : S ⟶ Spec (.of k)) [IsProper s] (dim : topologicalKrullDim S = 2)
    (q : X ⟶ Spec (.of k)) [IsProper q] (f : S ⟶ X) (tri : f ≫ q = s)
    (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]
    (small : topologicalKrullDim f.image < 2) :
    let a := schemePullbackClassHom f (pointLineClass L)
    surfacePicardForm s dim.le a a = 0 := by
  have low : topologicalKrullDim (𝟙 S ≫ f).image < 2 := by rwa [Category.id_comp]
  exact (pullback_surface_square s dim f L).trans
    (intersectionNumber_pullback_eq_zero k s q f tri (𝟙 S) 2 dim.le (fun _ => L) low)

private theorem proper_quasiCompact (g : S ⟶ X) [IsProper g] : QuasiCompact g :=
  inferInstance

set_option maxHeartbeats 450000 in
theorem square_pos_of_image_surface [IsIntegral S]
    (s : S ⟶ Spec (.of k)) [IsProper s] (dim : topologicalKrullDim S = 2)
    (q : X ⟶ Spec (.of k)) [IsProper q] (f : S ⟶ X) (tri : f ≫ q = s)
    (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] (amp : Scheme.Modules.IsAmple X L)
    (image : topologicalKrullDim f.image = 2) :
    let a := schemePullbackClassHom f (pointLineClass L)
    0 < surfacePicardForm s dim.le a a := by
  let g := 𝟙 S ≫ f
  letI pg : IsProper g := isProper_comp_of_structureMap k s q f tri (𝟙 S)
  letI : QuasiCompact g := @proper_quasiCompact S X g pg
  letI : IsIntegral g.image := Stacks.Chow.isIntegral_image g
  letI proper : IsProper g.toImage := Stacks.Chow.isProper_toImage g
  letI : LocallyOfFiniteType g.toImage := proper.toLocallyOfFiniteType
  have dg : topologicalKrullDim g.image = ((2 : ℕ) : WithBot ℕ∞) := by
    unfold g
    rw [Category.id_comp]
    exact image
  have pos : 0 < degreeOver g.toImage := by
    apply degreeOver_pos
    apply (trdeg_functionField_eq_zero_iff_finite g.toImage).mp
    exact trdeg_functionField_eq_zero_of_eq_genericPoint g.toImage fun _ hz =>
      eq_genericPoint_of_map_eq_genericPoint_of_dim_eq (d := 2) g.toImage g.toImage.isClosedMap dim dg hz
  have eq := intersectionNumber_pullback_eq_degreeOver_mul k s q f tri (𝟙 S) 2 dim (fun _ => L) dg
  refine lt_of_lt_of_eq ?_ ((pullback_surface_square s dim f L).trans eq).symm
  exact mul_pos (Int.natCast_pos.mpr pos)
    (intersectionNumber_pos k q g.imageι 2 dg (fun _ => L) (fun _ => amp))

private theorem incompatible_surface {G : Type*} [AddCommGroup G] (F : G →+ G →+ ℤ)
    (a b m : G) (comm : F b a = F a b) (rel : (2 : ℤ) • m + b = (3 : ℤ) • a)
    (zero : F a a = 0) (pos : 0 < F b b) (ma : 0 ≤ F m a) (mb : 0 ≤ F m b) : False := by
  have h (x : G) : 2 * F m x + F b x = 3 * F a x := by
    let E : G →+ ℤ := AddMonoidHom.mk' (fun z => F z x) (fun u v => by
      simp only [map_add,AddMonoidHom.add_apply])
    have c := congrArg E rel
    rw [map_add,map_zsmul,map_zsmul] at c
    simpa [zsmul_eq_mul, E] using c
  have ha := h a
  have hb := h b
  omega

/-- If one ample pullback collapses the surface and the other does not,
every global section of the half-difference (3A−B)/2 vanishes. -/
theorem contraction_vanishing [IsIntegral S]
    (s : S ⟶ Spec (.of k)) [IsProper s] (dim : topologicalKrullDim S = 2)
    (q : X ⟶ Spec (.of k)) [IsProper q] (f : S ⟶ X) (tri : f ≫ q = s)
    (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] (amp : Scheme.Modules.IsAmple X L)
    (small : topologicalKrullDim f.image < 2)
    (r : Y ⟶ Spec (.of k)) [IsProper r] (g : S ⟶ Y) (w : g ≫ r = s)
    (H : Y.Modules) [Stacks.Ample.IsInvertibleModule Y H] (hH : Scheme.Modules.IsAmple Y H)
    (image : topologicalKrullDim g.image = 2)
    (M : S.Modules) [Stacks.Ample.IsInvertibleModule S M]
    (rel : (2 : ℤ) • pointLineClass M + schemePullbackClassHom g (pointLineClass H) =
      (3 : ℤ) • schemePullbackClassHom f (pointLineClass L)) (t : Γ(M, ⊤)) : t = 0 := by
  by_contra nz
  exact incompatible_surface (surfacePicardForm s dim.le) _ _ _
    (surfacePicardForm_comm s dim.le _ _) rel (square_zero_of_image_small s dim q f tri L small)
    (square_pos_of_image_surface s dim r g w H hH image)
    (effective_pullback_nonneg s dim M t nz q f tri L amp)
    (effective_pullback_nonneg s dim M t nz r g w H hH)

end FanoThreefolds.PanelE.GenusBound.Point
