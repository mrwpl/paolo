import StacksFrontier.AlgebraicGeometry.Blowup.ReesAlgebra.Proper
import StacksFrontier.AlgebraicGeometry.Blowup.Transform.InverseImageCentre
import StacksFrontier.AlgebraicGeometry.Divisors.DivisorPicardClassPullback
import StacksFrontier.AlgebraicGeometry.F6Rank89.IdealSheafStalk
import StacksFrontier.AlgebraicGeometry.Picard.GaloisDescent.Pullback

open AlgebraicGeometry CategoryTheory Stacks.Divisors
open Stacks.Picard (ofScheme schemePullbackClass schemePullbackClassHom schemePullbackClass_comp)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Section

variable {X S : Scheme.{u}}

/-- A Cartier centre inside a closed subscheme is also the
scheme-theoretic inverse image of its composite image ideal. -/
theorem centre_comap (f : S ⟶ X) [IsClosedImmersion f] (C : S.IdealSheafData) :
    (C.subschemeι ≫ f).ker.comap f = C :=
  (ker_comap_of_factorization (C.subschemeι ≫ f) f C.subschemeι rfl).trans
    (Scheme.IdealSheafData.ker_subschemeι C)

/-- The blowup lifts the entire closed subscheme when the marked centre
is Cartier in it. Restricting the exceptional ideal recovers the original
ideal, including its scheme structure. -/
theorem lift_cartier_centre [IsLocallyNoetherian X]
    (f : S ⟶ X) [IsClosedImmersion f] (I : X.IdealSheafData)
    (C : S.IdealSheafData) [ec : IsEffectiveCartierDivisor C]
    (centre : (C.subschemeι ≫ f).ker = I) :
    ∃ j : S ⟶ blowUp I, IsClosedImmersion j ∧ j ≫ blowUpToBase I = f ∧
      (exceptionalIdeal I).comap j = C ∧
      (∀ h : S ⟶ blowUp I, h ≫ blowUpToBase I = f → h = j) := by
  have eq : I.comap f = C := by rw [← centre,centre_comap]
  have valid : Stacks.Blowup.IsCartierOver I (Over.mk f) := by
    change IsEffectiveCartierDivisor (I.comap f)
    rw [eq]
    exact ec
  let j := blowUpLift I f valid
  have tri : j ≫ blowUpToBase I = f := blowUpLift_comp I f valid
  letI : IsClosedImmersion (j ≫ blowUpToBase I) := by rw [tri]; infer_instance
  refine ⟨j,IsClosedImmersion.of_comp j (blowUpToBase I),tri,?_,
    fun h hh => blowUpLift_unique I f valid h hh⟩
  change (I.comap (blowUpToBase I)).comap j = C
  rw [← Scheme.IdealSheafData.comap_comp,tri,eq]

/-- Restriction of both generators to the lifted subscheme. This gives
the restriction of every integral linear combination as well. -/
theorem lift_classes (f : S ⟶ X) (I : X.IdealSheafData)
    (C : S.IdealSheafData) [ec : IsEffectiveCartierDivisor C]
    (j : S ⟶ blowUp I) (tri : j ≫ blowUpToBase I = f)
    (exceptional : (exceptionalIdeal I).comap j = C) :
    let r := schemePullbackClassHom j
    let p := schemePullbackClassHom (blowUpToBase I)
    let e := picardClass (exceptionalIdeal I)
    r e = picardClass C ∧ (∀ a : ofScheme X, r (p a) = schemePullbackClassHom f a) ∧
      ∀ (a : ofScheme X) (i m : ℤ),
        r (i • p a - m • e) = i • schemePullbackClassHom f a - m • picardClass C := by
  letI : IsPullbackDefined j (exceptionalIdeal I) := by
    change IsEffectiveCartierDivisor ((exceptionalIdeal I).comap j)
    rw [exceptional]
    exact ec
  let r := schemePullbackClassHom j
  let p := schemePullbackClassHom (blowUpToBase I)
  let e := picardClass (exceptionalIdeal I)
  have he : r e = picardClass C :=
    (schemePullbackClass_picardClass j (exceptionalIdeal I)).trans (picardClass_congr exceptional)
  have hp (a : ofScheme X) : r (p a) = schemePullbackClassHom f a :=
    (schemePullbackClass_comp j (blowUpToBase I) a).trans
      (congrArg (fun g => schemePullbackClass g a) tri)
  refine ⟨he,hp,fun a i m => ?_⟩
  change r (i • p a - m • e) = _
  rw [map_sub,map_zsmul,map_zsmul,he,hp]

end FanoThreefolds.PanelE.GenusBound.Section
