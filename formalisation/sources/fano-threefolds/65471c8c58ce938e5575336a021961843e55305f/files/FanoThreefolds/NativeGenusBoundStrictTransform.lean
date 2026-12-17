import FanoThreefolds.NativeGenusBoundBlowupLift
import MMP.AlgebraicGeometry.Resolution.Blowup.HypersurfaceTransform
import StacksFrontier.AlgebraicGeometry.Blowup.Transform.Birational
import StacksFrontier.AlgebraicGeometry.Blowup.Transform.CartierCentre
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.Summands
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierPrimeDivisor
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierPullbackCorollaries
import StacksFrontier.AlgebraicGeometry.Divisors.IntegralDivisorMultiplicity
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Dominant

open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Divisors
open Stacks.Picard (schemePullbackClassHom)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Section

variable {k : Type u} [Field k] {X S : Scheme.{u}}

/-- A smooth closed immersion has smooth scheme-theoretic image over k. -/
theorem smooth_image (s : X ⟶ Spec (.of k)) (j : S ⟶ X) [IsClosedImmersion j]
    (I : X.IdealSheafData) (image : j.ker = I) (sm : Smooth (j ≫ s)) :
    Smooth (I.subschemeι ≫ s) := by
  subst I
  letI : IsIso j.toImage :=
    IsClosedImmersion.isIso_of_ker_eq j j.imageι j.toImage j.toImage_imageι
      (Scheme.IdealSheafData.ker_subschemeι j.ker).symm
  have tri : j.ker.subschemeι ≫ s = inv j.toImage ≫ j ≫ s := by
    apply (IsIso.eq_inv_comp j.toImage).mpr
    rw [← Category.assoc, show j.toImage ≫ j.ker.subschemeι = j from j.toImage_imageι]
  rw [tri]
  infer_instance

theorem pure_cartier [IsLocallyNoetherian X] (D : X.IdealSheafData)
    [ec : IsEffectiveCartierDivisor D] [IsIntegral D.subscheme] :
    MMP.Mori.IsPureCodimOne D.support := by
  let P := PrimeDivisor.ofEffectiveCartier D ec
  let Z := IrreducibleCloseds.closureSingleton P.genericPoint
  have support : (Z : Set X) = D.support := by
    change closure {D.subschemeι (_root_.genericPoint D.subscheme)} = (D.support : Set X)
    rw [← Set.image_singleton,
      D.subschemeι.isClosedEmbedding.isClosedMap.closure_image_eq_of_continuous
        D.subschemeι.continuous,
      genericPoint_closure, Set.image_univ, D.range_subschemeι]
  intro W hW
  have le : W ≤ Z := show (W : Set X) ⊆ (Z : Set X) from hW.1.trans support.ge
  have eq : W = Z := le_antisymm le (hW.2 support.le le)
  rw [eq]
  exact P.codimension_closureSingleton_genericPoint

/-- The strict transform is the closed lift. The exceptional divisor
appears with multiplicity one in the total transform. -/
theorem transform_ideal [CharZero k] (s : X ⟶ Spec (.of k)) [Smooth s]
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D] [IsIntegral D.subscheme]
    [Smooth (D.subschemeι ≫ s)] (I : X.IdealSheafData)
    (C : D.subscheme.IdealSheafData) [ec : IsEffectiveCartierDivisor C]
    (centre : (C.subschemeι ≫ D.subschemeι).ker = I)
    (sm : Smooth (C.subschemeι ≫ D.subschemeι ≫ s))
    (j : D.subscheme ⟶ blowUp I) (tri : j ≫ blowUpToBase I = D.subschemeι) :
    j.ker * exceptionalIdeal I = D.comap (blowUpToBase I) := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : Smooth (I.subschemeι ≫ s) :=
    smooth_image s (C.subschemeι ≫ D.subschemeι) I centre (by rwa [Category.assoc])
  have le : D ≤ I := (Scheme.IdealSheafData.ker_subschemeι D).ge.trans
    ((Scheme.Hom.le_ker_comp C.subschemeι D.subschemeι).trans centre.le)
  have hyp : MMP.Resolution.IsSmoothHypersurface s D :=
    ⟨(MMP.Mori.isSmoothScheme_iff _).2 inferInstance,pure_cartier D⟩
  have eq := (MMP.Resolution.ker_canonicalLift_subschemeι_mul_comap_eq_comap s
    ((MMP.Mori.isSmoothScheme_iff s).2 inferInstance) D I hyp
    ((MMP.Mori.isSmoothScheme_iff _).2 inferInstance) le).2.1
  have comap : I.comap D.subschemeι = C := by rw [← centre,centre_comap]
  let p := blowUpToBase (I.comap D.subschemeι)
  letI : IsIso p := isIso_blowUpToBase_of_isEffectiveCartierDivisor (I.comap D.subschemeι)
    (by rw [comap]; exact ec)
  let l := MMP.Resolution.canonicalLift D.subschemeι I
  have face : l ≫ blowUpToBase I = p ≫ D.subschemeι :=
    MMP.Resolution.canonicalLift_comp_blowUpToBase D.subschemeι I
  have valid : Stacks.Blowup.IsCartierOver I (Over.mk D.subschemeι) := by
    change IsEffectiveCartierDivisor (I.comap D.subschemeι)
    rw [comap]
    exact ec
  have same : inv p ≫ l = j :=
    (blowUpLift_unique I D.subschemeι valid (inv p ≫ l)
      (by rw [Category.assoc,face,IsIso.inv_hom_id_assoc])).trans
        (blowUpLift_unique I D.subschemeι valid j tri).symm
  rw [← same,Scheme.Hom.ker_comp_of_isIso]
  exact eq

/-- The strict-transform ideal is Cartier and has the expected class.
Nonzero centre and dominance follow from the original Cartier member. -/
theorem class_of_transform [IsIntegral X] (D : X.IdealSheafData)
    [ec : IsEffectiveCartierDivisor D] (I : X.IdealSheafData) (le : D ≤ I)
    (F : (blowUp I).IdealSheafData)
    (total : F * exceptionalIdeal I = D.comap (blowUpToBase I)) :
    ∃ ef : IsEffectiveCartierDivisor F,
      letI := ef
      picardClass F = schemePullbackClassHom (blowUpToBase I) (picardClass D) -
        picardClass (exceptionalIdeal I) := by
  have nz : I ≠ ⊥ := fun eq => ne_bot_of_isEffectiveCartierDivisor ec
    (bot_unique (le.trans eq.le))
  letI : IsIntegral (blowUp I) := isIntegral_blowUp I nz
  letI : IsDominant (blowUpToBase I) := (isBirational_blowUpToBase I nz).isDominant
  letI defined : IsPullbackDefined (blowUpToBase I) D :=
    isPullbackDefined_of_isDominant (blowUpToBase I) D ec
  letI ef : IsEffectiveCartierDivisor F :=
    isEffectiveCartierDivisor_left_of_mul F (exceptionalIdeal I) (by rw [total]; exact defined)
  refine ⟨ef,eq_sub_iff_add_eq.mpr ?_⟩
  exact (picardClass_mul F (exceptionalIdeal I)).symm.trans
    ((picardClass_congr total).trans (schemePullbackClass_picardClass (blowUpToBase I) D).symm)

/-- Blow up the scheme-theoretic image of a smooth Cartier centre on
an integral smooth member. The member itself embeds into the blowup,
and both Picard classes on the exceptional intersection are identified. -/
theorem lifted_member [CharZero k] (s : X ⟶ Spec (.of k)) [Smooth s] [IsIntegral X]
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D] [IsIntegral D.subscheme]
    [Smooth (D.subschemeι ≫ s)] (I : X.IdealSheafData)
    (C : D.subscheme.IdealSheafData) [IsEffectiveCartierDivisor C]
    (centre : (C.subschemeι ≫ D.subschemeι).ker = I)
    (sm : Smooth (C.subschemeι ≫ D.subschemeι ≫ s)) :
    ∃ j : D.subscheme ⟶ blowUp I, IsClosedImmersion j ∧ j ≫ blowUpToBase I = D.subschemeι ∧
      (exceptionalIdeal I).comap j = C ∧ j.ker * exceptionalIdeal I = D.comap (blowUpToBase I) ∧
      ∃ ef : IsEffectiveCartierDivisor j.ker,
        letI := ef
        picardClass j.ker = schemePullbackClassHom (blowUpToBase I) (picardClass D) -
          picardClass (exceptionalIdeal I) ∧
        schemePullbackClassHom j (picardClass (exceptionalIdeal I)) = picardClass C := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  obtain ⟨j,closed,tri,exc,_⟩ := lift_cartier_centre D.subschemeι I C centre
  have total := transform_ideal s D I C centre sm j tri
  have le : D ≤ I := (Scheme.IdealSheafData.ker_subschemeι D).ge.trans
    ((Scheme.Hom.le_ker_comp C.subschemeι D.subschemeι).trans centre.le)
  obtain ⟨ef,cls⟩ := class_of_transform D I le j.ker total
  exact ⟨j,closed,tri,exc,total,ef,cls,(lift_classes D.subschemeι I C j tri exc).1⟩

end FanoThreefolds.PanelE.GenusBound.Section
