import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
import DelPezzo.CastelnuovoIncidenceGraph
import DelPezzo.Comparisons
import MMP.AlgebraicGeometry.Intersection.Surface.Symmetry
import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.BaseChange
import StacksFrontier.AlgebraicGeometry.Divisors.ReducedSubschemeStalkInf
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.IrreducibleSeparablyClosed
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.Reduced

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace FanoThreefolds.PanelB.DegreeBound

noncomputable section

/-- In the affine generic-fibre square the map to the fraction field is the
actual morphism from the stalk at the generic point. -/
theorem genericParameter_fractionRing (B : Scheme.{u}) [IsIntegral B] [IsAffine B] :
    letI := (B.fromSpecStalk (genericPoint B)).appTop.hom.toAlgebra
    IsFractionRing Γ(B,⊤) Γ(Spec B.functionField,⊤) := by
  letI : Nonempty (⊤ : B.Opens) := ⟨⟨genericPoint B,trivial⟩⟩
  letI := (B.fromSpecStalk (genericPoint B)).appTop.hom.toAlgebra
  letI := functionField_isFractionRing_of_isAffineOpen B ⊤ (isAffineOpen_top B)
  let e : B.functionField ≃ₐ[Γ(B,⊤)] Γ(Spec B.functionField,⊤) :=
    { (Scheme.ΓSpecIso B.functionField).symm.commRingCatIsoToRingEquiv with
      commutes' := fun x => by
        change (Scheme.ΓSpecIso B.functionField).inv ((B.germToFunctionField ⊤) x) =
          (B.fromSpecStalk (genericPoint B)).appTop x
        rw [Scheme.fromSpecStalk_appTop]
        simp only [homOfLE_refl, CategoryTheory.op_id, Functor.map_id, Category.comp_id,
          CommRingCat.comp_apply] <;> rfl }
  exact IsFractionRing.of_algEquiv e

/-- Global functions on the generic fibre of an **affine** chart are its actual
localization at the nonzero functions of the parameter space, through the two
displayed structural pullbacks. In particular a factorial chart stays factorial. -/
theorem factorial_of_generic_affine_square {P T B : Scheme.{u}} [IsAffine T]
    [IsIntegral B] [IsAffine B] {h : P ⟶ T} {s : P ⟶ Spec B.functionField}
    {q : T ⟶ B} (sq : IsPullback h s q (B.fromSpecStalk (genericPoint B)))
    [UniqueFactorizationMonoid Γ(T,⊤)] :
    IsAffine P ∧ UniqueFactorizationMonoid Γ(P,⊤) := by
  let g := B.fromSpecStalk (genericPoint B)
  letI := q.appTop.hom.toAlgebra
  letI := g.appTop.hom.toAlgebra
  letI := h.appTop.hom.toAlgebra
  letI := s.appTop.hom.toAlgebra
  letI := (q.appTop ≫ h.appTop).hom.toAlgebra
  letI : IsScalarTower Γ(B,⊤) Γ(T,⊤) Γ(P,⊤) := .of_algebraMap_eq fun _ => rfl
  have w : q.appTop ≫ h.appTop = g.appTop ≫ s.appTop := by
    simpa only [Scheme.Hom.comp_appTop] using congrArg Scheme.Hom.appTop sq.w
  letI : IsScalarTower Γ(B,⊤) Γ(Spec B.functionField,⊤) Γ(P,⊤) :=
    .of_algebraMap_eq fun x => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom w) x
  letI : IsFractionRing Γ(B,⊤) Γ(Spec B.functionField,⊤) := genericParameter_fractionRing B
  have po : Algebra.IsPushout Γ(B,⊤) Γ(T,⊤) Γ(Spec B.functionField,⊤) Γ(P,⊤) :=
    CommRingCat.isPushout_iff_isPushout.mp (isPushout_appTop_of_isPullback sq)
  letI : IsLocalization (Algebra.algebraMapSubmonoid Γ(T,⊤) (nonZeroDivisors Γ(B,⊤))) Γ(P,⊤) :=
    (Algebra.isLocalization_iff_isPushout (nonZeroDivisors Γ(B,⊤)) Γ(Spec B.functionField,⊤)).mpr po
  exact ⟨IsAffine.of_isPullback sq, UniqueFactorizationMonoid.of_isLocalization
    (Algebra.algebraMapSubmonoid Γ(T,⊤) (nonZeroDivisors Γ(B,⊤))) Γ(P,⊤)⟩

end

end FanoThreefolds.PanelB.DegreeBound
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.NonvanishingOpen (nonvanishingOpen)

universe u

namespace FanoThreefolds.PanelB.DegreeBound

noncomputable section

private local instance invertibleMarkedPencil {X : Scheme.{u}} (H : X.Modules)
    [h : Stacks.Ample.IsInvertibleModule X H] :
    SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property H := h

/-- On the whole incidence, and therefore after every parameter pullback, the
ideal of the divisor (t=0) is the full common base ideal ((s,t)). -/
theorem markedPencil_boundary_ideal {X T : Scheme.{u}} (H : X.Modules)
    [Stacks.Ample.IsInvertibleModule X H] (s t : Γ(H,⊤))
    (p : T ⟶ (DelPezzo.affinePencilIncidence H s t).subscheme) :
    let I := DelPezzo.affinePencilIncidence H s t
    let r := p ≫ I.subschemeι ≫ (AffineSpace (ULift.{u} Unit) X ↘ X)
    (zeroScheme X H t).comap r = (zeroScheme X H s ⊔ zeroScheme X H t).comap r := by
  let I := DelPezzo.affinePencilIncidence H s t
  let proj := AffineSpace (ULift.{u} Unit) X ↘ X
  let r := p ≫ I.subschemeι ≫ proj
  let E := (zeroScheme X H t).comap r
  let a := (E.subschemeι ≫ p) ≫ I.subschemeι
  have tzero : pullbackGlobalSections (a ≫ proj) H t = 0 := by
    apply (pullbackSection_eq_zero_iff_factorsThrough_zeroScheme X H t _).2
    apply (factorsThrough_ideal_iff_ideal_le_ker _ _).2
    change zeroScheme X H t ≤ (a ≫ proj).ker
    have h : zeroScheme X H t ≤ E.map r :=
      Scheme.IdealSheafData.le_map_iff_comap_le.mpr le_rfl
    simpa only [Scheme.IdealSheafData.map,a,r,Category.assoc] using h
  have pencil := (DelPezzo.affinePencil_factors_iff H s t a).mp
    ⟨E.subschemeι ≫ p,rfl⟩
  change pullbackGlobalSections (a ≫ proj) H s +
    a.appTop (AffineSpace.coord X (ULift.up ())) • pullbackGlobalSections (a ≫ proj) H t = 0 at pencil
  have szero : pullbackGlobalSections (a ≫ proj) H s = 0 := by
    rw [tzero,smul_zero,add_zero] at pencil
    exact pencil
  have hs := (factorsThrough_ideal_iff_ideal_le_ker _ _).1
    ((pullbackSection_eq_zero_iff_factorsThrough_zeroScheme X H s _).1 szero)
  have hs' : zeroScheme X H s ≤ E.map r := by
    simpa only [Scheme.IdealSheafData.map,a,r,Category.assoc] using hs
  change E = (zeroScheme X H s ⊔ zeroScheme X H t).comap r
  rw [Scheme.IdealSheafData.comap_sup, sup_eq_right.mpr
    (Scheme.IdealSheafData.le_map_iff_comap_le.mp hs')]

/-- The open complement of that boundary on the actual generic pencil member
is an affine localization of the factorial chart of the original variety. -/
theorem markedPencil_factorial_chart {k : Type u} [Field k] {X T : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (s t : Γ(H,⊤)) (aff : IsAffine (nonvanishingOpen X H t).toScheme)
    (uf : UniqueFactorizationMonoid Γ((nonvanishingOpen X H t).toScheme,⊤))
    (g : T ⟶ (DelPezzo.affinePencilIncidence H s t).subscheme)
    (q : T ⟶ Spec (AffineSpace (ULift.{u} Unit) (Spec (.of k))).functionField)
    (sq : IsPullback g q ((DelPezzo.affinePencilIncidence H s t).subschemeι ≫
      AffineSpace.map (ULift.{u} Unit) f)
      ((AffineSpace (ULift.{u} Unit) (Spec (.of k))).fromSpecStalk (genericPoint _))) :
    let r := g ≫ (DelPezzo.affinePencilIncidence H s t).subschemeι ≫
      (AffineSpace (ULift.{u} Unit) X ↘ X)
    let V := r ⁻¹ᵁ nonvanishingOpen X H t
    IsAffine V.toScheme ∧ UniqueFactorizationMonoid Γ(V.toScheme,⊤) := by
  let I := DelPezzo.affinePencilIncidence H s t
  let π := I.subschemeι ≫ (AffineSpace (ULift.{u} Unit) X ↘ X)
  let U := nonvanishingOpen X H t
  let V := π ⁻¹ᵁ U
  let v := π ∣_ U
  letI : IsIso v := DelPezzo.isIso_affinePencil_projection_restrict H s t
  letI : IsAffine U.toScheme := aff
  letI : IsAffine V.toScheme := IsAffine.of_isIso v
  let e : Γ(U.toScheme,⊤) ≃+* Γ(V.toScheme,⊤) :=
    (Scheme.Γ.mapIso (asIso v).op).commRingCatIsoToRingEquiv
  letI : UniqueFactorizationMonoid Γ(V.toScheme,⊤) :=
    e.toMulEquiv.uniqueFactorizationMonoid uf
  change IsAffine ((g ≫ π) ⁻¹ᵁ U).toScheme ∧
    UniqueFactorizationMonoid Γ(((g ≫ π) ⁻¹ᵁ U).toScheme,⊤)
  rw [Scheme.Hom.comp_preimage]
  exact factorial_of_generic_affine_square ((isPullback_morphismRestrict g V).paste_vert sq)

end
end FanoThreefolds.PanelB.DegreeBound
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u
namespace FanoThreefolds.PanelB.DegreeBound

noncomputable section

private local instance invertibleMarkedBase {X : Scheme.{u}} (H : X.Modules)
    [h : Stacks.Ample.IsInvertibleModule X H] :
    SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property H := h

/-- Over a closed subscheme of the scheme-theoretic base locus the entire affine pencil
is the constant affine line. The comparison commutes with its inclusion in the incidence. -/
theorem markedPencil_constant_total {X : Scheme.{u}} (H : X.Modules)
    [Stacks.Ample.IsInvertibleModule X H] (s t : Γ(H,⊤)) (C : X.IdealSheafData)
    (base : zeroScheme X H s ⊔ zeroScheme X H t ≤ C) :
    let I := DelPezzo.affinePencilIncidence H s t
    let p := AffineSpace (ULift.{u} Unit) X ↘ X
    let c := AffineSpace (ULift.{u} Unit) C.subscheme ↘ C.subscheme
    ∃ b : AffineSpace (ULift.{u} Unit) C.subscheme ⟶ I.subscheme,
      b ≫ I.subschemeι = AffineSpace.map (ULift.{u} Unit) C.subschemeι ∧
      IsPullback b c (I.subschemeι ≫ p) C.subschemeι := by
  let I := DelPezzo.affinePencilIncidence H s t
  let N := ULift.{u} Unit
  let m := AffineSpace.map N C.subschemeι
  let p := AffineSpace N X ↘ X
  let c := AffineSpace N C.subscheme ↘ C.subscheme
  let outer := AffineSpace.isPullback_map (n := N) C.subschemeι
  have vanish (w : Γ(H,⊤)) (hw : zeroScheme X H w ≤ C) :
      pullbackGlobalSections (m ≫ p) H w = 0 := by
    apply (pullbackSection_eq_zero_iff_factorsThrough_zeroScheme X H w _).2
    refine ⟨c ≫ Scheme.IdealSheafData.inclusion hw,?_⟩
    simpa only [Category.assoc,Scheme.IdealSheafData.inclusion_subschemeι] using outer.w.symm
  have eqn : pullbackGlobalSections (m ≫ p) H s +
      m.appTop (AffineSpace.coord X (ULift.up ())) • pullbackGlobalSections (m ≫ p) H t = 0 := by
    rw [vanish s (le_sup_left.trans base),vanish t (le_sup_right.trans base),smul_zero,add_zero]
  obtain ⟨b,hb⟩ := (DelPezzo.affinePencil_factors_iff H s t m).mpr eqn
  change b ≫ I.subschemeι = m at hb
  refine ⟨b,hb,IsPullback.mk' ?_ ?_ ?_⟩
  · rw [← Category.assoc,hb]; exact outer.w
  · intro W a a' h h'
    refine outer.hom_ext ?_ h'
    change a ≫ m = a' ≫ m
    calc a ≫ m = (a ≫ b) ≫ I.subschemeι :=
           (congrArg (a ≫ ·) hb.symm).trans (Category.assoc _ _ _).symm
         _ = (a' ≫ b) ≫ I.subschemeι := h =≫ I.subschemeι
         _ = a' ≫ m := (Category.assoc _ _ _).trans (congrArg (a' ≫ ·) hb)
  · intro W a a' h
    have w : (a ≫ I.subschemeι) ≫ p = a' ≫ C.subschemeι := by
      simpa only [Category.assoc] using h
    obtain ⟨l,h₁,h₂⟩ := outer.exists_lift (a ≫ I.subschemeι) a' w
    refine ⟨l,(cancel_mono I.subschemeι).1 ?_,h₂⟩
    calc (l ≫ b) ≫ I.subschemeι = l ≫ m := (Category.assoc _ _ _).trans (congrArg (l ≫ ·) hb)
         _ = a ≫ I.subschemeι := h₁

/-- The inverse image of each closed base subscheme on *any* pencil member is its
actual scalar extension, with both structure maps specified. It applies to each marked prime
and to their union even where the two curves meet. -/
theorem markedPencil_constant_member {X S T Y : Scheme.{u}} (f : X ⟶ S) (H : X.Modules)
    [Stacks.Ample.IsInvertibleModule X H] (s t : Γ(H,⊤)) (C : X.IdealSheafData)
    (base : zeroScheme X H s ⊔ zeroScheme X H t ≤ C)
    (h : T ⟶ AffineSpace (ULift.{u} Unit) S)
    (g : Y ⟶ (DelPezzo.affinePencilIncidence H s t).subscheme) (q : Y ⟶ T)
    (sq : IsPullback g q ((DelPezzo.affinePencilIncidence H s t).subschemeι ≫
      AffineSpace.map (ULift.{u} Unit) f) h) :
    let r := g ≫ (DelPezzo.affinePencilIncidence H s t).subschemeι ≫
      (AffineSpace (ULift.{u} Unit) X ↘ X)
    let E := C.comap r
    ∃ b : E.subscheme ⟶ C.subscheme,
      b ≫ C.subschemeι = E.subschemeι ≫ r ∧
      IsPullback b (E.subschemeι ≫ q) (C.subschemeι ≫ f)
        (h ≫ (AffineSpace (ULift.{u} Unit) S ↘ S)) := by
  let N := ULift.{u} Unit
  let I := DelPezzo.affinePencilIncidence H s t
  let π := I.subschemeι ≫ (AffineSpace N X ↘ X)
  let r := g ≫ π
  let E := C.comap r
  let b := Scheme.IdealSheafData.subschemeMap _ _ r (C.le_map_comap r)
  let bSquare := (Stacks.Bertini.isPullback_subschemeι_comap C r).flip
  obtain ⟨a,ha,asq⟩ := markedPencil_constant_total H s t C base
  let c := AffineSpace N C.subscheme ↘ C.subscheme
  have comm : b ≫ C.subschemeι = (E.subschemeι ≫ g) ≫ π := by
    simpa only [Category.assoc] using bSquare.w
  obtain ⟨v,hc,hv⟩ := asq.flip.exists_lift b (E.subschemeι ≫ g) comm
  change v ≫ c = b at hc
  have left : IsPullback v E.subschemeι a g :=
    IsPullback.of_right (h₁₂ := c) (by rw [hc]; exact bSquare) hv asq.flip
  have mid : IsPullback v (E.subschemeι ≫ q) (AffineSpace.map N (C.subschemeι ≫ f)) h := by
    have w : a ≫ I.subschemeι ≫ AffineSpace.map N f = AffineSpace.map N (C.subschemeι ≫ f) := by
      rw [← Category.assoc,ha,AffineSpace.map_comp]
    rw [← w]
    exact left.paste_vert sq
  refine ⟨b,bSquare.w,?_⟩
  rw [← hc]
  exact mid.paste_horiz (AffineSpace.isPullback_map (n := N) (C.subschemeι ≫ f)).flip

end
end FanoThreefolds.PanelB.DegreeBound
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.Divisors (IsEffectiveCartierDivisor)

universe u
namespace FanoThreefolds.PanelB.DegreeBound
noncomputable section

private local instance invertibleMarkedCurve {X : Scheme.{u}} (H : X.Modules)
    [h : Stacks.Ample.IsInvertibleModule X H] :
    SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property H := h

abbrev markedPencilToOriginal {X Y : Scheme.{u}} (H : X.Modules)
    [Stacks.Ample.IsInvertibleModule X H] (s t : Γ(H,⊤))
    (g : Y ⟶ (DelPezzo.affinePencilIncidence H s t).subscheme) : Y ⟶ X :=
  g ≫ (DelPezzo.affinePencilIncidence H s t).subschemeι ≫ (AffineSpace (ULift.{u} Unit) X ↘ X)

variable {k K : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Field K]
  {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k)) (H : X.Modules)
  [Stacks.Ample.IsInvertibleModule X H] (s t : Γ(H,⊤))
  (h : Spec (.of K) ⟶ AffineSpace (ULift.{u} Unit) (Spec (.of k)))
  (g : Y ⟶ (DelPezzo.affinePencilIncidence H s t).subscheme) (q : Y ⟶ Spec (.of K))
  (sq : IsPullback g q ((DelPezzo.affinePencilIncidence H s t).subschemeι ≫
    AffineSpace.map (ULift.{u} Unit) f) h)

include h q sq in
/-- A reduced base curve stays reduced, and its lifted ideal pushes back to the
original ideal. In particular distinct base curves stay distinct on every field-valued member. -/
theorem markedPencil_reduced_base (C : X.IdealSheafData) [IsReduced C.subscheme]
    (base : AlgebraicGeometry.zeroScheme X H s ⊔ AlgebraicGeometry.zeroScheme X H t ≤ C) :
    let r := markedPencilToOriginal H s t g
    IsReduced (C.comap r).subscheme ∧ (C.comap r).map r = C := by
  let r := markedPencilToOriginal H s t g
  let E := C.comap r
  let z := h ≫ (AffineSpace (ULift.{u} Unit) (Spec (.of k)) ↘ Spec (.of k))
  obtain ⟨b,comm,pb⟩ := markedPencil_constant_member f H s t C base h g q sq
  change b ≫ C.subschemeι = E.subschemeι ≫ r at comm
  have pbE : IsPullback b (E.subschemeι ≫ q) (C.subschemeι ≫ f) z := pb
  letI reduced : GeometricallyReduced (C.subschemeι ≫ f) := geometricallyReduced_of_isReduced _
  have red : IsReduced E.subscheme :=
    reduced.1 (K := K) z (Z := E.subscheme) b (E.subschemeι ≫ q) pbE
  have sur : Surjective z := ⟨fun x => ⟨IsLocalRing.closedPoint K,Subsingleton.elim _ _⟩⟩
  letI : Surjective b := MorphismProperty.of_isPullback (P := @Surjective) pbE.flip sur
  refine ⟨red,?_⟩
  change (E.subschemeι ≫ r).ker = C
  rw [← comm]
  exact C.eq_ker_comp_subschemeι_of_surjective b

include h q sq in
/-- A marked integral curve becomes an integral effective Cartier divisor of the actual
smooth surface over the parameter field. No smoothness of that curve is needed. -/
theorem markedPencil_integral_component [LocallyOfFiniteType f] [Smooth q] [IsIntegral Y]
    (dimY : topologicalKrullDim Y = 2) (C : X.IdealSheafData) [IsIntegral C.subscheme]
    (dimC : topologicalKrullDim C.subscheme = 1)
    (base : AlgebraicGeometry.zeroScheme X H s ⊔ AlgebraicGeometry.zeroScheme X H t ≤ C) :
    let E := C.comap (markedPencilToOriginal H s t g)
    IsIntegral E.subscheme ∧ topologicalKrullDim E.subscheme = 1 ∧ IsEffectiveCartierDivisor E := by
  let E := C.comap (markedPencilToOriginal H s t g)
  let z := h ≫ (AffineSpace (ULift.{u} Unit) (Spec (.of k)) ↘ Spec (.of k))
  obtain ⟨b,_,pb⟩ := markedPencil_constant_member f H s t C base h g q sq
  let qc := C.subschemeι ≫ f
  have pbE : IsPullback b (E.subschemeι ≫ q) qc z := pb
  letI : GeometricallyReduced qc := geometricallyReduced_of_isReduced qc
  letI : GeometricallyIrreducible qc := geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed k _ qc
  have geom : GeometricallyIntegral qc := GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible qc
  letI intE : IsIntegral E.subscheme :=
    geom.1 (K := K) z (Z := E.subscheme) b (E.subschemeι ≫ q) pbE
  letI : Algebra k K := (Spec.preimage z).hom.toAlgebra
  have zSpec : Spec.map (CommRingCat.ofHom (algebraMap k K)) = z := Spec.map_preimage z
  have dimE : topologicalKrullDim E.subscheme = 1 :=
    (topologicalKrullDim_baseChange k K b (E.subschemeι ≫ q) qc (by rw [zSpec]; exact pbE)).trans dimC
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian q
  letI : IsNormal Y := isNormal_of_isRegular _ (isRegular_of_smooth_over_field q)
  obtain ⟨P,eqP⟩ := DelPezzo.exists_primeDivisor_of_integralCurve q dimY
    (show MMP.Mori.IsCurveIn E from ⟨intE,dimE⟩)
  refine ⟨intE,dimE,?_⟩
  have primeCartier : IsEffectiveCartierDivisor P.idealSheaf :=
    MMP.Threefold.Resolution.isEffectiveCartierDivisor_idealSheaf_of_isSmoothScheme
      ((MMP.Mori.isSmoothScheme_iff q).2 inferInstance) P
  exact (congrArg (fun J : Y.IdealSheafData => IsEffectiveCartierDivisor J) eqP).mp primeCartier

end
end FanoThreefolds.PanelB.DegreeBound
end

