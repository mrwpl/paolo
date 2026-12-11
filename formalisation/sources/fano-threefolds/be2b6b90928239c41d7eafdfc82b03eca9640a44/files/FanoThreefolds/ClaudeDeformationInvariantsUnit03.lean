import FanoThreefolds.ClaudeDeformationInvariantsUnit02
import StacksFrontier.AlgebraicGeometry.Picard.GaloisDescent.Pullback

/-!
# Unit 03: integral divisibility of `-K` is invariant under over-field isomorphism

Actual proof: for `e : X ≅ Z` over `k`, the intrinsic anticanonical sheaf of `X` is isomorphic to
`e^*(-K_Z)` (`PanelE.pointBase_anticanonicalIso`), so its Picard class is the image of the class of
`-K_Z` under the pullback homomorphism `e^* : Pic(Z) →+ Pic(X)`
(`Stacks.Picard.pullbackClass_classOf`, `Stacks.Picard.schemePullbackClassHom`).  A divisibility
`[-K_Z] = n • L` therefore pulls back to `[-K_X] = n • e^* L`.
-/

open AlgebraicGeometry CategoryTheory
universe u
namespace FanoThreefolds.PanelF.Claude20261208
open FanoThreefolds.PanelF.API20261208

variable {k : Type u} [Field k]

theorem anticanonicalDivisible_of_overIso {X Z : SchemeOverField k} (iso : OverIso X Z)
    {n : ℤ} (hZ : AnticanonicalDivisible Z n) : AnticanonicalDivisible X n := by
  obtain ⟨e, tri⟩ := iso
  obtain ⟨projZ, smZ, dimZ, L, hL⟩ := hZ
  obtain ⟨projX, intX, dimX⟩ := threefoldGeometryOverIso e X.map Z.map tri projZ dimZ
  letI := projZ
  letI := projX
  letI := smZ
  letI smX : Smooth X.map := by rw [← tri]; infer_instance
  letI : MMP.Mori.IsVariety k Z.map := projZ.toIsVariety
  letI : SmoothOfRelativeDimension 3 Z.map :=
    MMP.Intersection.smoothOfRelativeDimension_of_isVariety Z.map 3 dimZ
  letI : Stacks.Ample.IsInvertibleModule Z.obj (canonicalBundle Z.map) :=
    Stacks.Discriminant.isInvertible_relativeDifferentialForms Z.map 3
  have invZ := PanelG.threefoldAnticanonicalInvertible Z.map dimZ
  have invX := PanelG.threefoldAnticanonicalInvertible X.map dimX
  have hZinv := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _
    (sheafDual (canonicalBundle Z.map))).2 invZ
  have hXinv := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _
    (sheafDual (canonicalBundle X.map))).2 invX
  have hPinv := Stacks.RingedSpace.modulePullback_isInvertible_of e.hom.toLRSHom.toShHom
    (sheafDual (canonicalBundle Z.map)) hZinv
  refine ⟨projX, smX, dimX, Stacks.Picard.schemePullbackClass e.hom L, ?_⟩
  have h1 : X.obj.picardClass (sheafDual (canonicalBundle X.map)) hXinv =
      X.obj.picardClass ((Scheme.Modules.pullback e.hom).obj
        (sheafDual (canonicalBundle Z.map))) hPinv :=
    (Scheme.picardClass_eq_iff _ _ _ _ _).2
      ⟨(PanelE.pointBase_anticanonicalIso X.map Z.map e tri).symm⟩
  have h2 : Stacks.Picard.schemePullbackClass e.hom
      (Z.obj.picardClass (sheafDual (canonicalBundle Z.map)) hZinv) =
      X.obj.picardClass ((Scheme.Modules.pullback e.hom).obj
        (sheafDual (canonicalBundle Z.map))) hPinv :=
    Stacks.Picard.pullbackClass_classOf _ _ _
  have h3 : Stacks.Picard.schemePullbackClass e.hom (n • L) =
      n • Stacks.Picard.schemePullbackClass e.hom L :=
    map_zsmul (Stacks.Picard.schemePullbackClassHom e.hom) n L
  exact h1.trans (h2.symm.trans ((congrArg (Stacks.Picard.schemePullbackClass e.hom) hL).trans h3))

theorem anticanonicalDivisible_iff_of_overIso {X Z : SchemeOverField k} (iso : OverIso X Z)
    (n : ℤ) : AnticanonicalDivisible X n ↔ AnticanonicalDivisible Z n :=
  ⟨fun hX => anticanonicalDivisible_of_overIso (overIso_symm iso) hX,
    fun hZ => anticanonicalDivisible_of_overIso iso hZ⟩

end FanoThreefolds.PanelF.Claude20261208
