import FanoThreefolds.QuadricsRegularCurve
import StacksFrontier.AlgebraicGeometry.Divisors.DivisorPicardClass
import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.CanonicalSectionOrder
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeUnits
import FanoThreefolds.PanelBPencilPicard
import StacksFrontier.AlgebraicGeometry.ClosedImmersion.IdealSheafComapMap
import StacksFrontier.AlgebraicGeometry.Divisors.SplitClosedImmersionIdeal
import FanoThreefolds.PanelBMarkedExceptional
import FanoThreefolds.PanelBGenericSurfaceGeometry
import FanoThreefolds.PanelBMarkedConic
import FanoThreefolds.PanelBPointedSurfaceModels
import FanoThreefolds.PanelBRestartBoundCombined

section
open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite

universe u
namespace FanoThreefolds.PanelB.DegreeBound

attribute [local instance] recognitionDivisorInvertible
@[instance_reducible] noncomputable local instance markedLiftTensor (Y : Scheme.{u}) :
    MonoidalCategory Y.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal Y.sheaf.obj Y.ringCatSheaf.property

/-- A decomposition of the restricted polarization in the integral Picard group
lifts to a second member on the original threefold. Its intersection with the
first member is the product ideal of the two supplied divisors. -/
theorem lift_boundary_divisors_to_section {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (amp : Scheme.Modules.IsAmple X H) (square : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
    (t : H.sections) (reg : IsRegularSection X.sheaf.obj X.ringCatSheaf.property t) :
    let B := zeroScheme X H (t.eval (op ⊤))
    let G := (Scheme.Modules.pullback B.subschemeι).obj H
    letI gi : Stacks.Ample.IsInvertibleModule B.subscheme G := isInvertible_pullbackObj B.subschemeι H
    ∀ [IsIntegral B.subscheme] (E R : B.subscheme.IdealSheafData)
      [Stacks.Divisors.IsEffectiveCartierDivisor E] [Stacks.Divisors.IsEffectiveCartierDivisor R],
      B.subscheme.picardClass G ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ G).2 gi) =
        Stacks.Divisors.picardClass E + Stacks.Divisors.picardClass R →
      ∃ w : Γ(H, ⊤), pullbackGlobalSections B.subschemeι H w ≠ 0 ∧
        zeroScheme B.subscheme G (pullbackGlobalSections B.subschemeι H w) = E * R := by
  intro B G integral E R ec rc classEq
  letI gi : Stacks.Ample.IsInvertibleModule B.subscheme G := isInvertible_pullbackObj B.subschemeι H
  let T := E * R
  let C := Stacks.Divisors.modulesInvertibleSheaf T
  let cinv := Stacks.Divisors.isTensorInvertible_invertibleSheaf T
  let ginv := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ G).2 gi
  obtain ⟨e⟩ := (B.subscheme.picardClass_eq_iff C G cinv ginv).1
    ((Stacks.Divisors.picardClass_mul E R).trans classEq.symm)
  let v := Stacks.Divisors.canonicalSection T
  let z := e.hom.app ⊤ v
  have nv : v ≠ 0 := by
    simpa only [Stacks.Divisors.canonicalSections_eval_top] using canonicalSections_eval_top_ne_zero T inferInstance
  have nz : z ≠ 0 := by
    intro zero
    have eqn : e.hom.val.app (op ⊤) v = e.hom.val.app (op ⊤) 0 :=
      zero.trans (e.hom.val.app (op ⊤)).hom.map_zero.symm
    exact nv (Scheme.Modules.hom_app_injective e (op ⊤) eqn)
  have sur := (restriction_to_regular_member s H t reg (recognitionConstantRank s)
    (recognitionStructureCohomology s hd H amp square 1 (by decide))).1
  obtain ⟨w,hw⟩ := sur z
  refine ⟨w,hw.trans_ne nz,?_⟩
  rw [hw]
  letI : Stacks.Ample.IsInvertibleModule B.subscheme C :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ C).1 cinv
  exact (Stacks.Divisors.zeroScheme_congr_iso e v).trans (Stacks.Divisors.zeroScheme_canonicalSection' T)

end FanoThreefolds.PanelB.DegreeBound
end

section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite Stacks.Divisors

universe u
namespace FanoThreefolds.PanelB.DegreeBound
noncomputable section

attribute [local instance] recognitionDivisorInvertible

/-- The ideal of a reference curve in the original threefold remembers the curve
with its complete scheme structure and its map to the threefold. -/
def markedReferenceIso {X S : Scheme.{u}} (i : S ⟶ X) [IsClosedImmersion i] (E : S.IdealSheafData) :
    E.subscheme ≅ (E.map i).subscheme := by
  let f : E.subscheme ⟶ X := E.subschemeι ≫ i
  letI : IsClosedImmersion f := inferInstanceAs (IsClosedImmersion (E.subschemeι ≫ i))
  exact (asIso f.toImage : E.subscheme ≅ f.image)

theorem markedReferenceIso_triangle {X S : Scheme.{u}} (i : S ⟶ X) [IsClosedImmersion i]
    (E : S.IdealSheafData) :
    (markedReferenceIso i E).hom ≫ (E.map i).subschemeι = E.subschemeι ≫ i := by
  let f : E.subscheme ⟶ X := E.subschemeι ≫ i
  change f.toImage ≫ f.imageι = f
  exact Scheme.Hom.toImage_imageι f

/-- Ordinary scheme-theoretic union of the two marked reference curves is the
base scheme of the actual lifted pencil in X, including where the curves meet. -/
theorem markedReference_union {X : Scheme.{u}} (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (s t : Γ(H,⊤)) :
    let D := AlgebraicGeometry.zeroScheme X H s
    let i := D.subschemeι
    ∀ [IsIntegral D.subscheme] [IsLocallyNoetherian D.subscheme]
      (E R : D.subscheme.IdealSheafData) [IsIntegral E.subscheme] [IsIntegral R.subscheme]
      [IsEffectiveCartierDivisor E] [IsEffectiveCartierDivisor R], E ≠ R →
      AlgebraicGeometry.zeroScheme D.subscheme ((Scheme.Modules.pullback i).obj H) (pullbackGlobalSections i H t) = E * R →
      E.map i ≠ R.map i ∧
        D ⊔ AlgebraicGeometry.zeroScheme X H t = Scheme.IdealSheafData.vanishingIdeal ((E.map i).support ⊔ (R.map i).support) := by
  intro D i _ _ E R _ _ _ _ distinct cut
  have separate : E.map i ≠ R.map i := by
    intro eqn
    apply distinct
    simpa only [Scheme.IdealSheafData.comap_map_of_isClosedImmersion] using congrArg (fun J => J.comap i) eqn
  let A := E.map i
  let B := R.map i
  letI : IsIntegral A.subscheme := IsIntegral.of_isIso (markedReferenceIso i E).hom
  letI : IsIntegral B.subscheme := IsIntegral.of_isIso (markedReferenceIso i R).hom
  have cut' : (AlgebraicGeometry.zeroScheme X H t).comap i = E ⊓ R :=
    (Stacks.Divisors.zeroScheme_pullback i H t).symm.trans (cut.trans (distinct_cartier_curves_union E R distinct))
  have mapped := congrArg (fun J : D.subscheme.IdealSheafData => J.map i) cut'
  refine ⟨separate,?_⟩
  simp only [Stacks.IdealSheaf.map_comap_of_isClosedImmersion,Scheme.IdealSheafData.map_inf,
    Scheme.IdealSheafData.ker_subschemeι] at mapped
  rw [sup_comm,Scheme.IdealSheafData.vanishingIdeal_sup,
    ← A.eq_vanishingIdeal_of_isReduced_subscheme A.support rfl,
    ← B.eq_vanishingIdeal_of_isReduced_subscheme B.support rfl]
  have kernel : i.ker = D := D.ker_subschemeι
  change AlgebraicGeometry.zeroScheme X H t ⊔ D = E.map i ⊓ R.map i
  exact (congrArg (fun J : X.IdealSheafData => AlgebraicGeometry.zeroScheme X H t ⊔ J)
    kernel.symm).trans mapped

end
end FanoThreefolds.PanelB.DegreeBound
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace DelPezzo Stacks.Divisors
universe u
namespace FanoThreefolds.PanelB.DegreeBound
noncomputable section

set_option maxHeartbeats 800000

attribute [local instance] recognitionDivisorInvertible

/-- A marked original exceptional curve, regarded in any smooth del Pezzo member of the
actual pencil with the same anticanonical polarization, is a rational curve of degree one
and square minus one in that member. The parameter and the ambient fields can differ. -/
theorem markedPencil_opposite_member_numbers {k L : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [Field L] [IsAlgClosed L] [CharZero L] {X Y : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (H : X.Modules) [invH : Stacks.Ample.IsInvertibleModule X H]
    (s t : Γ(H,⊤)) (h : Spec (.of L) ⟶ AffineSpace (ULift.{u} Unit) (Spec (.of k)))
    (g : Y ⟶ (DelPezzo.affinePencilIncidence H s t).subscheme) (q : Y ⟶ Spec (.of L))
    (sq : IsPullback g q ((DelPezzo.affinePencilIncidence H s t).subschemeι ≫
      AffineSpace.map (ULift.{u} Unit) f) h) (surf : IsSmoothProjectiveIntegralSurface q)
    (anti : IntrinsicAnticanonicalAmple q)
    (polar : Stacks.Picard.schemePullbackClassHom (markedPencilToOriginal H s t g) (X.picardClass H invH) =
      -CubicPicard.canonical q surf) :
    let D := AlgebraicGeometry.zeroScheme X H s
    let i := D.subschemeι
    let r := markedPencilToOriginal H s t g
    ∀ (ref : IsSmoothProjectiveIntegralSurface (i ≫ f))
      (E : D.subscheme.IdealSheafData) [IsEffectiveCartierDivisor E]
      (dim : topologicalKrullDim E.subscheme = 1)
      (line : ∃ a : projectiveLine k ≅ E.subscheme,
        a.hom ≫ E.subschemeι ≫ i ≫ f = projectiveLine k ↘ Spec (.of k))
      (unitDegree : CubicPicard.form (i ≫ f) ref (Stacks.Picard.schemePullbackClassHom i
        (X.picardClass H invH)) (picardClass E) = 1)
      (base : D ⊔ AlgebraicGeometry.zeroScheme X H t ≤ E.map i),
      let J := (E.map i).comap r
      ∀ [IsEffectiveCartierDivisor J] [IsIntegral J.subscheme],
        CubicPicard.form q surf (picardClass J) (picardClass J) = -1 ∧
        CubicPicard.form q surf (Stacks.Picard.schemePullbackClassHom r (X.picardClass H invH)) (picardClass J) = 1 := by
  intro D i r ref E ec dim line unitDegree base J jc integ
  let A := E.map i
  let e := markedReferenceIso i E
  have triE : e.inv ≫ E.subschemeι ≫ i = A.subschemeι :=
    (e.inv_comp_eq).mpr (markedReferenceIso_triangle i E).symm
  let z := h ≫ (AffineSpace (ULift.{u} Unit) (Spec (.of k)) ↘ Spec (.of k))
  letI : Algebra k L := (Spec.preimage z).hom.toAlgebra
  have fieldTri : specMapAlgebraMap k L = z := Spec.map_preimage z
  obtain ⟨a,ta,pb⟩ := markedPencil_constant_member f H s t A base h g q sq
  change IsPullback a (J.subschemeι ≫ q) (A.subschemeι ≫ f) z at pb
  have pb' : IsPullback (a ≫ e.inv) (J.subschemeι ≫ q) (E.subschemeι ≫ i ≫ f) (specMapAlgebraMap k L) := by
    rw [fieldTri]
    exact pb.of_iso (Iso.refl _) e.symm (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simpa only [Iso.refl_hom,Iso.symm_hom,Category.comp_id,Category.assoc]
        using (congrArg (fun a => a ≫ f) triE).symm) (by simp)
  have deg : CubicPicard.form q surf (Stacks.Picard.schemePullbackClassHom r (X.picardClass H invH))
      (picardClass J) = 1 := by
    refine (HighDegree.marked_pairing_field_extension (i ≫ f) q ref surf i r H E J dim.le
      (a ≫ e.inv) ?_ pb').trans unitDegree
    simpa only [Category.assoc,triE] using ta
  obtain ⟨l,lo⟩ := line
  have ext := HighDegree.marked_projective_line_field_extension (E.subschemeι ≫ i ≫ f)
    (J.subschemeι ≫ q) (a ≫ e.inv) pb' l lo
  have classEq : Stacks.Picard.schemePullbackClassHom r (X.picardClass H invH) =
      -CubicPicard.canonical q surf := polar
  have antiDegree : CubicPicard.form q surf (-CubicPicard.canonical q surf) (picardClass J) = 1 :=
    (congrArg (fun c : Stacks.Picard.ofScheme Y => CubicPicard.form q surf c (picardClass J))
      classEq).symm.trans deg
  exact ⟨HighDegree.marked_square_of_rational q surf anti J antiDegree ext,deg⟩

end
end FanoThreefolds.PanelB.DegreeBound
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory TopologicalSpace Opposite DelPezzo Stacks.Divisors
universe u
namespace FanoThreefolds.PanelB.DegreeBound
noncomputable section

attribute [local instance] recognitionDivisorInvertible FanoThreefolds.recognitionTwistsMonoidal

/-- A marked reference cut with two distinct integral components, the first an actual
polarization-degree-one projective line, excludes degree six. All fields and all fibre
products in the obstruction are those of this fixed pencil. -/
theorem markedPencil_degree_ne_six {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [hX : IsProjectiveVariety k f] [Smooth f]
    (dx : topologicalKrullDim X = 3) (H : X.Modules) [invH : Stacks.Ample.IsInvertibleModule X H]
    (amp : Scheme.Modules.IsAmple X H) (root : Nonempty (sheafDual (FanoThreefolds.canonicalBundle f) ≅ H ⊗ H))
    (gen : Function.Surjective (zmultiplesHom X.picardGroup (X.picardClass H invH)))
    (s t : Γ(H,⊤)) (ns : s ≠ 0) (nt : t ≠ 0) :
    let D := AlgebraicGeometry.zeroScheme X H s
    let i := D.subschemeι
    ∀ (ref : IsSmoothProjectiveIntegralSurface (i ≫ f)) (E R : D.subscheme.IdealSheafData)
      [IsIntegral E.subscheme] [IsIntegral R.subscheme] [IsEffectiveCartierDivisor E] [IsEffectiveCartierDivisor R],
      topologicalKrullDim E.subscheme = 1 → topologicalKrullDim R.subscheme = 1 → E ≠ R →
      (∃ a : projectiveLine k ≅ E.subscheme, a.hom ≫ E.subschemeι ≫ i ≫ f = projectiveLine k ↘ Spec (.of k)) →
      CubicPicard.form (i ≫ f) ref (Stacks.Picard.schemePullbackClassHom i (X.picardClass H invH)) (picardClass E) = 1 →
      AlgebraicGeometry.zeroScheme D.subscheme ((Scheme.Modules.pullback i).obj H) (pullbackGlobalSections i H t) = E * R →
      selfIntersectionNumber k f (𝟙 X) 3 dx.le H ≠ 6 := by
  intro D i ref E R iE iR cE cR dimE dimR different line unitDegree cut six
  letI : IsIntegral X := hX.toIsVariety.toIsIntegral
  letI : IsProper f := isProper_of_isProjectiveMorphism f hX.isProjective
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  letI : IsNoetherian X := ⟨⟩
  letI : IsProjectiveVariety k (i ≫ f) := ref.1
  letI : IsIntegral D.subscheme := ref.1.toIsVariety.toIsIntegral
  letI : Smooth (i ≫ f) := ref.2.1
  letI : IsLocallyNoetherian D.subscheme := LocallyOfFiniteType.isLocallyNoetherian (i ≫ f)
  let A := E.map i
  let B := R.map i
  letI : IsIntegral A.subscheme := IsIntegral.of_isIso (markedReferenceIso i E).hom
  letI : IsIntegral B.subscheme := IsIntegral.of_isIso (markedReferenceIso i R).hom
  have dA : topologicalKrullDim A.subscheme = 1 :=
    (IsHomeomorph.topologicalKrullDim_eq _ (Scheme.homeoOfIso (markedReferenceIso i E).symm).isHomeomorph).trans dimE
  have dB : topologicalKrullDim B.subscheme = 1 :=
    (IsHomeomorph.topologicalKrullDim_eq _ (Scheme.homeoOfIso (markedReferenceIso i R).symm).isHomeomorph).trans dimR
  obtain ⟨separate,base⟩ := markedReference_union H s t E R different cut
  have baseA : D ⊔ AlgebraicGeometry.zeroScheme X H t ≤ A := by
    rw [base,Scheme.IdealSheafData.vanishingIdeal_sup,← A.eq_vanishingIdeal_of_isReduced_subscheme A.support rfl]
    exact inf_le_left
  let P := AffineSpace (ULift.{u} Unit) (Spec (.of k))
  let K := P.functionField
  let η := P.fromSpecStalk (genericPoint P)
  let family := (DelPezzo.affinePencilIncidence H s t).subschemeι ≫ AffineSpace.map (ULift.{u} Unit) f
  let Y := pullback family η
  let g := pullback.fst family η
  let q := pullback.snd family η
  let r := markedPencilToOriginal H s t g
  let M := A.comap r
  let V := Stacks.Picard.schemePullbackClassHom r (X.picardClass H invH)
  obtain ⟨pr,sm,geo,iy,dy,cM,cN,iM,iN,_,_,generated⟩ := markedPencil_generic_surface_and_generators
    f H s t ns nt amp gen ref.2.2 A B dA dB separate base
  letI : IsEffectiveCartierDivisor M := cM
  letI : IsIntegral M.subscheme := iM
  letI : IsProper q := pr
  letI : Smooth q := sm
  letI : GeometricallyIntegral q := geo
  letI : IsIntegral Y := iy
  let kmap := η ≫ (P ↘ Spec (.of k))
  letI : Algebra k K := (Spec.preimage kmap).hom.toAlgebra
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let L := AlgebraicClosure K
  letI : Normal K L := {
    toIsAlgebraic := AlgebraicClosure.isAlgebraic K
    splits' := fun x => (AlgebraicClosure.isAlgClosed K).splits
      (Polynomial.map (algebraMap K L) (minpoly K x)) }
  letI : IsGalois K L := isGalois_iff.mpr ⟨inferInstance,inferInstance⟩
  let τ := specMapAlgebraMap K L
  let b := pullback.fst q τ
  let o := pullback.snd q τ
  let g' := b ≫ g
  let r' := markedPencilToOriginal H s t g'
  let J := A.comap r'
  have member := (IsPullback.of_hasPullback q τ).paste_horiz (IsPullback.of_hasPullback family η)
  have tri : b ≫ r = r' := by simp only [r,r',g',markedPencilToOriginal,Category.assoc]
  have pulled : J = M.comap b := by
    change A.comap r' = (A.comap r).comap b
    rw [← tri,Scheme.IdealSheafData.comap_comp]
  obtain ⟨surf,anti,square,pol⟩ := markedPencil_geometric_generic_invariants f dx H amp root s t ns ref.2.2 L
  letI : IsProjectiveVariety L o := surf.1
  letI : IsIntegral (pullback q τ) := surf.1.toIsVariety.toIsIntegral
  letI : Smooth o := surf.2.1
  have re := markedPencil_integral_component f H s t (τ ≫ η) g' o member surf.2.2 A dA baseA
  letI : IsEffectiveCartierDivisor J := re.2.2
  letI : IsIntegral J.subscheme := re.1
  have pvar : Stacks.Picard.schemePullbackClassHom b V =
      Stacks.Picard.schemePullbackClassHom r' (X.picardClass H invH) :=
    (Stacks.Picard.schemePullbackClass_comp b r (X.picardClass H invH)).trans
      (congrArg (fun f => Stacks.Picard.schemePullbackClass f (X.picardClass H invH)) tri)
  have hv := markedPencil_opposite_member_numbers f H s t (τ ≫ η) g' o member surf anti
    (pvar.symm.trans pol) ref E dimE line unitDegree baseA
  letI : IsPullbackDefined b M := by
    change IsEffectiveCartierDivisor (M.comap b)
    rw [← pulled]
    exact re.2.2
  have clM : Stacks.Picard.schemePullbackClassHom b (picardClass M) = picardClass J :=
    (schemePullbackClass_picardClass b M).trans (picardClass_congr pulled.symm)
  apply HighDegree.degree_six_marked_obstruction K L q V (picardClass M) surf anti (six ▸ square) pol _ generated
  dsimp only
  rw [clM,pvar]
  exact hv

end
end FanoThreefolds.PanelB.DegreeBound
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory TopologicalSpace Opposite DelPezzo Stacks.Divisors
universe u
namespace FanoThreefolds.PanelB.DegreeBound

attribute [local instance] recognitionDivisorInvertible FanoThreefolds.recognitionTwistsMonoidal

/-- Degree six does not occur for a primitive, ample generator of the actual Picard
group of an index-two smooth projective integral threefold over its original field.
No marked pencil, Picard fact about a geometric generic surface, or geometric
rank-one assumption is part of the statement. -/
theorem primitive_degree_ne_six {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [hX : IsProjectiveVariety k f] [Smooth f]
    (dx : topologicalKrullDim X = 3) (H : X.Modules) [invH : Stacks.Ample.IsInvertibleModule X H]
    (amp : Scheme.Modules.IsAmple X H) (root : Nonempty (sheafDual (FanoThreefolds.canonicalBundle f) ≅ H ⊗ H))
    (gen : Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H invH))) :
    selfIntersectionNumber k f (𝟙 X) 3 dx.le H ≠ 6 := by
  classical
  intro six
  obtain ⟨t,nt,reg,sm,integ,dim⟩ := primitive_smooth_hyperplane f dx H amp root gen (by rw [six]; decide)
  let v := t.eval (op ⊤)
  let D := AlgebraicGeometry.zeroScheme X H v
  let i := D.subschemeι
  let p := i ≫ f
  let G := (Scheme.Modules.pullback i).obj H
  letI gi : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i H
  let cG := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ G).2 gi
  letI : Smooth p := sm
  letI : IsIntegral D.subscheme := integ
  letI : IsLocallyNoetherian D.subscheme := LocallyOfFiniteType.isLocallyNoetherian p
  letI : IsNormal D.subscheme := isNormal_of_isRegular _ (isRegular_of_smooth_over_field p)
  obtain ⟨ref,⟨pol⟩,anti,square⟩ := adjointSurface_of_regular_member f dx H amp root t reg sm integ dim
  letI : IsProjectiveVariety k p := ref.1
  letI : MMP.Mori.IsVariety k p := ref.1.toIsVariety
  letI : CompactSpace D.subscheme := QuasiCompact.compactSpace_of_compactSpace p
  obtain ⟨ref',anti',d',polar⟩ := unmarked_geometric_surface_transport p p i i (Iso.refl _) (by simp)
    (by simp) H 6 ref anti (six ▸ square) pol
  obtain ⟨L,R,ne,ec,rc,add,degree⟩ := HighDegree.exists_degree_six_surface_mark p ref' anti' d'
  let E := L.val.idealSheaf
  let F := R.idealSheaf
  letI : IsEffectiveCartierDivisor E := ec
  letI : IsEffectiveCartierDivisor F := rc
  letI : IsIntegral E.subscheme := L.val.integral
  letI : IsIntegral F.subscheme := R.integral
  have distinct : E ≠ F := by
    intro eqn
    apply ne
    have injective : Function.Injective (AlgebraicGeometry.PrimeDivisor.idealSheaf (X := D.subscheme)) := by
      intro a b hab
      cases a
      cases b
      cases hab
      rfl
    exact injective eqn
  have ecurve := MMP.Flips.isCurveIn_idealSheaf_of_topologicalKrullDim_eq_two ref'.1.toIsVariety ref'.2.2 L.val
  have fcurve := MMP.Flips.isCurveIn_idealSheaf_of_topologicalKrullDim_eq_two ref'.1.toIsVariety ref'.2.2 R
  have classEq : D.subscheme.picardClass G cG = picardClass E + picardClass F :=
    ((CubicPicard.pullbackClass_of_iso i H G _ cG (Iso.refl _)).symm.trans polar).trans add.symm
  obtain ⟨w,nw,cut⟩ := lift_boundary_divisors_to_section f dx H amp root t reg E F classEq
  have nw' : w ≠ 0 := fun h => nw ((congrArg (pullbackGlobalSections i H) h).trans (map_zero _))
  exact markedPencil_degree_ne_six f dx H amp root gen.2 v w nt nw' ref' E F
    ecurve.2 fcurve.2 distinct L.property.2.1 (by rw [polar]; exact degree) cut six

end FanoThreefolds.PanelB.DegreeBound
end

section
open CategoryTheory AlgebraicGeometry

universe u
namespace FanoThreefolds.PanelB.DegreeBound

/-- The numerical range of primitive index-two polarizations, using an ordinary
pencil in degrees seven through nine and a marked pencil in degree six. -/
theorem primitiveIndexTwoDegreeBoundStatement_proved : PrimitiveIndexTwoDegreeBoundStatement.{u} := by
  intro k _ _ _ X s _ _ hd H invH h amp root gen
  have pos := (lower_bound_and_delta s hd H amp root).1
  have bound := primitive_degree_le_six s hd H amp root gen
  have six := primitive_degree_ne_six s hd H amp root gen
  exact ⟨pos, by omega⟩

/-- Apply the primitive bound to the intrinsic primitive generator provided by
the numerical rank-one and exact anticanonical index hypotheses. -/
theorem rankOneExactIndexTwoAllowedDegreesStatement_proved : RankOneExactIndexTwoAllowedDegreesStatement.{u} :=
  rankOneExactIndexTwoAllowedDegrees_of_primitiveBound primitiveIndexTwoDegreeBoundStatement_proved

end FanoThreefolds.PanelB.DegreeBound
end

