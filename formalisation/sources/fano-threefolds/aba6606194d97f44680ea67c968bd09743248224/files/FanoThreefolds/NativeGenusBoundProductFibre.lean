import FanoThreefolds.NativeGenusBoundSurfaceContraction
import FanoThreefolds.NativeGenusBoundSectionCost
import FanoThreefolds.DegreeOneCurvePoint
import StacksFrontier.AlgebraicGeometry.Divisors.DivisorPicardClassPullback
import StacksFrontier.AlgebraicGeometry.Divisors.NormalSheafComap
import StacksFrontier.AlgebraicGeometry.Picard.HilbertAbelMapDegree
import StacksFrontier.Topology.Dimension.NowhereDense

/-! On a product of two curves, the divisor cut by a point of the
second curve is a copy of the first curve. This computes the two
ruling classes and bounds sections of the product polarization. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.Picard (schemePullbackClassHom schemePullbackClass_comp)
open Stacks.Divisors (picardClass IsEffectiveCartierDivisor)
open DelPezzo (IsSmoothProjectiveIntegralSurface)
open FanoThreefolds.PanelB.DegreeBound.HighDegree (pairing_with_cartier_curve)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Conic
open Flag

attribute [local instance] recognitionDivisorInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {S T P : Scheme.{u}}

private theorem inverse_image (r : S ⟶ P) (D : P.IdealSheafData) :
    IsPullback (D.comap r).subschemeι (Stacks.Divisors.comapSubschemeMap' r D) r D.subschemeι :=
  isPullback_of_isClosedImmersion _ _ _ _ (by simp)
    (by simp [Scheme.IdealSheafData.ker_subschemeι])

/-- A degree-one divisor on the second curve provides a Cartier section
of the first projection, with its scheme structure and Picard class. -/
theorem product_section [IsIntegral P] (t : T ⟶ Spec (.of k)) [Smooth t]
    (q : P ⟶ Spec (.of k)) [IsProper q] (d : topologicalKrullDim P = 1)
    (p : S ⟶ T) (r : S ⟶ P) (sq : IsPullback p r t q)
    (M : P.Modules) [Stacks.Ample.IsInvertibleModule P M]
    (m : invertibleCurveDegree k q d.le M = 1) (v : Γ(M,⊤)) (nz : v ≠ 0) :
    ∃ (D : S.IdealSheafData) (cart : IsEffectiveCartierDivisor D),
      letI := cart
      picardClass D = schemePullbackClassHom r (pointLineClass M) ∧
      IsIso (D.subschemeι ≫ p) := by
  let u := Stacks.SheafOfModules.sectionsOfTop M v
  have nv : u.eval (op ⊤) ≠ 0 :=
    (Stacks.SheafOfModules.sectionsOfTop_eval_top M v).trans_ne nz
  let C := AlgebraicGeometry.zeroScheme P M (u.eval (op ⊤))
  have reg := isRegularSection_of_eval_top_ne_zero M u nv
  letI hc : IsEffectiveCartierDivisor C :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection P M u).mpr reg
  letI : IsIso (C.subschemeι ≫ q) :=
    DegreeOnePreparation.isIso_zeroScheme_of_invertibleCurveDegree_one q d.le M u nv m
  let e : M ≅ Stacks.Divisors.divisorSheaf C := invertibleSheafIsoZeroSchemeOfIsRegularSection M u reg
  have cls : pointLineClass M = picardClass C :=
    (P.picardClass_eq_iff M (Stacks.Divisors.divisorSheaf C) _ _).2 ⟨e⟩
  letI : Smooth r := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @Smooth) sq inferInstance
  letI hr : Stacks.Divisors.IsPullbackDefined r C := Stacks.Divisors.isPullbackDefined_of_flat r C hc
  refine ⟨C.comap r,hr,?_,((inverse_image r C).paste_horiz sq).isIso_fst_of_isIso⟩
  rw [cls]
  exact (Stacks.Divisors.schemePullbackClass_picardClass r C).symm

private theorem image_lt_two (p : S ⟶ T) (d : topologicalKrullDim T = 1) :
    topologicalKrullDim p.image < 2 := by
  have bound := topologicalKrullDim_le_of_subset (Set.subset_univ (Set.range p.imageι.base))
  rw [topologicalKrullDim_range_eq p.imageι,topologicalKrullDim_univ,d] at bound
  exact lt_of_le_of_lt bound (by norm_num)

/-- Degree on a Cartier section of a morphism to a curve, in Picard classes. -/
theorem pairing_section (s : S ⟶ Spec (.of k)) (surf : IsSmoothProjectiveIntegralSurface s)
    (t : T ⟶ Spec (.of k)) [IsProper t] (dt : topologicalKrullDim T = 1)
    (p : S ⟶ T) (tri : p ≫ t = s)
    (D : S.IdealSheafData) [IsEffectiveCartierDivisor D] [IsIso (D.subschemeι ≫ p)]
    (L : T.Modules) [Stacks.Ample.IsInvertibleModule T L] :
    DelPezzo.CubicPicard.form s surf (schemePullbackClassHom p (pointLineClass L)) (picardClass D) =
      invertibleCurveDegree k t dt.le L := by
  letI : IsProper s := isProper_of_isProjectiveMorphism s surf.1.isProjective
  let A := (Scheme.Modules.pullback p).obj L
  letI iA : Stacks.Ample.IsInvertibleModule S A := isInvertible_pullbackObj p L
  let i := D.subschemeι
  have dim : topologicalKrullDim D.subscheme = 1 :=
    (IsHomeomorph.topologicalKrullDim_eq _ (i ≫ p).homeomorph.isHomeomorph).trans dt
  have face : (i ≫ p) ≫ t = i ≫ s := by rw [Category.assoc,tri]
  have pull : schemePullbackClassHom p (pointLineClass L) = pointLineClass A :=
    DelPezzo.CubicPicard.pullbackClass_of_iso p L A _ _ (Iso.refl _)
  let R := (Scheme.Modules.pullback i).obj A
  letI iR : Stacks.Ample.IsInvertibleModule D.subscheme R := isInvertible_pullbackObj i A
  have cls : schemePullbackClassHom (i ≫ p) (pointLineClass L) = pointLineClass R := by
    refine (schemePullbackClass_comp i p (pointLineClass L)).symm.trans ?_
    change schemePullbackClassHom i (schemePullbackClassHom p (pointLineClass L)) = _
    rw [pull]
    exact DelPezzo.CubicPicard.pullbackClass_of_iso i A R _ _ (Iso.refl _)
  rw [pull]
  refine (pairing_with_cartier_curve s surf D dim.le A).trans ?_
  let δ := invertibleCurveDegreeHom k (i ≫ s) dim.le
  have value : δ (pointLineClass R) = invertibleCurveDegree k (i ≫ s) dim.le R :=
    invertibleCurveDegreeHom_picardClass k (i ≫ s) dim.le R _
  exact value.symm.trans ((congrArg δ cls.symm).trans
    ((invertibleCurveDegreeHom_schemePullbackClass_of_isIso k (i ≫ p) face dt.le dim.le
      (pointLineClass L)).trans (invertibleCurveDegreeHom_picardClass k t dt.le L _)))

private theorem nontrivial_sections (k : Type u) [Field k] (V : Type*) [AddCommGroup V]
    [Module k V] (h : 0 < (Module.finrank k V : ℤ)) : Nontrivial V :=
  Module.nontrivial_of_finrank_pos (R := k) (by omega)

theorem no_sections_of_negative [IsIntegral S] (s : S ⟶ Spec (.of k)) [IsProper s]
    (d : topologicalKrullDim S = 2) (t : T ⟶ Spec (.of k)) [IsProper t]
    (p : S ⟶ T) (tri : p ≫ t = s) (L : T.Modules) [Stacks.Ample.IsInvertibleModule T L]
    (amp : Scheme.Modules.IsAmple T L) (a : S.picardGroup)
    (neg : DelPezzo.surfacePicardForm s d.le a (schemePullbackClassHom p (pointLineClass L)) < 0) :
    sections s a ≤ 0 := by
  let M := picardRep a
  letI inv : Stacks.Ample.IsInvertibleModule S M := isInvertible_picardRep a
  have cls : pointLineClass M = a := picardClass_picardRep a
  by_contra! pos
  have rank : 0 < (Module.finrank k (globalSectionsOverField k s M) : ℤ) := by
    exact pos.trans_eq ((congrArg (sections s) cls.symm).trans (sections_global s M _))
  letI : Nontrivial (globalSectionsOverField k s M) := nontrivial_sections k _ rank
  obtain ⟨v,nv⟩ := exists_ne (0 : globalSectionsOverField k s M)
  have nonneg := Point.effective_pullback_nonneg s d M v nv t p tri L amp
  rw [cls] at nonneg
  exact neg.not_ge nonneg

/-- The two classes on the exceptional product have pairing matrix
with zero diagonal and mixed entry two. At most six sections are
lost on restricting to the surface. -/
theorem product_rulings [IsAlgClosed k] [IsIntegral T] [IsIntegral P]
    (s : S ⟶ Spec (.of k)) (surf : IsSmoothProjectiveIntegralSurface s)
    (t : T ⟶ Spec (.of k)) [IsProper t] [Smooth t] (dt : topologicalKrullDim T = 1)
    (q : P ⟶ Spec (.of k)) [IsProper q] (dq : topologicalKrullDim P = 1)
    (p : S ⟶ T) (r : S ⟶ P) (sq : IsPullback p r t q) (tri : p ≫ t = s)
    (L : T.Modules) [Stacks.Ample.IsInvertibleModule T L] (amp : Scheme.Modules.IsAmple T L)
    (deg : invertibleCurveDegree k t dt.le L = 2)
    (M : P.Modules) [Stacks.Ample.IsInvertibleModule P M]
    (m : invertibleCurveDegree k q dq.le M = 1) (v : Γ(M,⊤)) (nz : v ≠ 0) :
    let B := DelPezzo.CubicPicard.form s surf
    let a := schemePullbackClassHom p (pointLineClass L)
    let b := schemePullbackClassHom r (pointLineClass M)
    B a a = 0 ∧ B a b = 2 ∧ B b b = 0 ∧ sections s (a + b) ≤ 6 := by
  letI : IsIntegral S := surf.1.toIsVariety.toIsIntegral
  letI : IsProper s := isProper_of_isProjectiveMorphism s surf.1.isProjective
  let B := DelPezzo.CubicPicard.form s surf
  let a := schemePullbackClassHom p (pointLineClass L)
  let b := schemePullbackClassHom r (pointLineClass M)
  obtain ⟨D,cart,cls,sec⟩ := product_section t q dq p r sq M m v nz
  letI : IsEffectiveCartierDivisor D := cart
  letI : IsIso (D.subschemeι ≫ p) := sec
  letI : Nonempty D.subscheme := ⟨inv (D.subschemeι ≫ p) (genericPoint T)⟩
  letI : IsIntegral D.subscheme := isIntegral_of_isOpenImmersion (D.subschemeι ≫ p)
  have dim : topologicalKrullDim D.subscheme = 1 :=
    (IsHomeomorph.topologicalKrullDim_eq _ (D.subschemeι ≫ p).homeomorph.isHomeomorph).trans dt
  have aa : B a a = 0 :=
    Point.square_zero_of_image_small s surf.2.2 t p tri L (image_lt_two p dt)
  have bb : B b b = 0 :=
    Point.square_zero_of_image_small s surf.2.2 q r (sq.w.symm.trans tri) M (image_lt_two r dq)
  have ab : B a b = 2 :=
    (congrArg (B a) cls.symm).trans ((pairing_section s surf t dt p tri D L).trans deg)
  have ba : B b a = 2 := (DelPezzo.surfacePicardForm_comm s surf.2.2.le b a).trans ab
  have sum : B (a+b) b = 2 := by rw [map_add,AddMonoidHom.add_apply,ab,bb,add_zero]
  have negative : B (a-b) a < 0 := by rw [map_sub,AddMonoidHom.sub_apply,aa,ba]; decide
  have empty : sections s (a-b) ≤ 0 :=
    no_sections_of_negative s surf.2.2 t p tri L amp (a-b) negative
  refine ⟨aa,ab,bb,?_⟩
  change picardClass D = b at cls
  have first := subtract_curve s surf D dim (a+b)
    (show 0 ≤ B (a+b) (picardClass D) from by rw [cls,sum]; decide)
  have second := subtract_curve s surf D dim a
    (show 0 ≤ B a (picardClass D) from by rw [cls,ab]; decide)
  change sections s (a+b) ≤ sections s (a+b-picardClass D) + (B (a+b) (picardClass D) + 1) at first
  change sections s a ≤ sections s (a-picardClass D) + (B a (picardClass D) + 1) at second
  rw [cls,add_sub_cancel_right,sum] at first
  rw [cls,ab] at second
  change sections s (a+b) ≤ 6
  omega

end FanoThreefolds.PanelE.GenusBound.Conic
