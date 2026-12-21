import FanoThreefolds.LowGenusThreeQuadricEuler
import FanoThreefolds.PanelEDoubleQuadricGeometry
import StacksFrontier.AlgebraicGeometry.AffineMorphismEuler.Basic

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.ProjectionFormula (tensorRightInvertible pushforwardTensorRightNatIso)

universe u
namespace FanoThreefolds.PanelE.LowGenus

attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
attribute [local instance] doubleQuadricTwistInvertible doubleQuadricCyclicInvertible doubleQuadricPullInvertible

@[instance_reducible] private noncomputable local instance splitTensor (S : Scheme.{u}) :
    MonoidalCategory S.Modules := Stacks.SheafOfModules.sheafTensorMonoidal S.sheaf.obj S.ringCatSheaf.2

variable {k : Type u} [Field k] {Q X : Scheme.{u}}

private noncomputable def splitPushforwardTwist (i : Q ⟶ AlgebraicGeometry.Proj (polyGrading k 4))
    (π : X ⟶ Q) (a : ℤ)
    (split : (Scheme.Modules.pushforward π).obj (doubleCoverStructure X) ≅
      doubleCoverStructure Q ⊞ restrictedTwist i a) (n : ℤ) :
    (Scheme.Modules.pushforward π).obj (doubleQuadricTwist i π n) ≅
      restrictedTwist i n ⊞ restrictedTwist i (a+n) := by
  let T := restrictedTwist i
  let L := T n
  let G := tensorRightInvertible Q L
  letI : Stacks.SheafOfModules.IsInvertible Q.presheaf Q.ringCatSheaf.2 L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).2 (doubleQuadricTwistInvertible i n)
  letI : G.IsEquivalence := Stacks.ProjectionFormula.isEquivalence_tensorRightInvertible Q L
  letI : G.Additive := Stacks.ProjectionFormula.additive_tensorRightInvertible Q L
  letI : PreservesBinaryBiproducts G := preservesBinaryBiproducts_of_preservesBiproducts G
  let left (S : Scheme.{u}) (M : S.Modules) :
      (tensorRightInvertible S M).obj (doubleCoverStructure S) ≅ M :=
    Stacks.SheafOfModules.Invertible.tensorProductLeftUnitor S.presheaf S.ringCatSheaf.2 M
  exact (Scheme.Modules.pushforward π).mapIso (left X (doubleQuadricTwist i π n)).symm ≪≫
    (pushforwardTensorRightNatIso π L).app (doubleCoverStructure X) ≪≫ G.mapIso split ≪≫
    G.mapBiprod (doubleCoverStructure Q) (T a) ≪≫
    biprod.mapIso (left Q L) (restrictedTwistProduct i a n (a+n) rfl)

private theorem splitTwistEuler (i : Q ⟶ AlgebraicGeometry.Proj (polyGrading k 4))
    [IsClosedImmersion i] (π : X ⟶ Q) [IsFinite π] (a : ℤ)
    (split : (Scheme.Modules.pushforward π).obj (doubleCoverStructure X) ≅
      doubleCoverStructure Q ⊞ restrictedTwist i a)
    (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (pol : doubleQuadricTwist i π 1 ≅ H) (n : ℤ) :
    linePowerEuler (π ≫ i ≫ projToSpecCoeff k 4) H n =
      embeddedTwistEuler i n + embeddedTwistEuler i (a+n) := by
  let q := i ≫ projToSpecCoeff k 4
  let V := doubleQuadricTwist i π n
  let T := restrictedTwist i
  let B : Q.Modules := T n ⊞ T (a+n)
  let G := (Scheme.Modules.pushforward π).obj V
  letI : IsLocallyNoetherian Q := LocallyOfFiniteType.isLocallyNoetherian q
  letI : IsProper q := inferInstanceAs (IsProper (i ≫ projToSpecCoeff k 4))
  letI : V.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k (π ≫ q) V
  letI : V.IsQuasicoherent := isQuasicoherent_of_isCoherent V
  letI hG : G.IsCoherent := Stacks.AlgebraicGeometry.FiniteDirectImageCoherent.isCoherent_pushforward_of_isFinite π V
  let e : G ≅ B := splitPushforwardTwist i π a split n
  letI : B.IsCoherent := Stacks.AlgebraicGeometry.RelativeSerreVanishing.isCoherent_of_iso e hG
  letI (r : ℤ) : (T r).IsCoherent := embeddedTwist_coherent i r
  let W := Stacks.Ample.tensorPowModule X H n
  letI : W.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k (π ≫ q) W
  let power : V ≅ W := doubleQuadricTwistPower i π n ≪≫
    Stacks.AlgebraicGeometry.HyperplaneTwistSequence.tensorPowModuleIsoOfIsoInt X _ H pol n
  let S := ShortComplex.mk (biprod.inl : T n ⟶ B) (biprod.snd : B ⟶ T (a+n)) (by simp [B])
  have short : S.ShortExact := (ShortComplex.Splitting.ofHasBinaryBiproduct (T n) (T (a+n))).shortExact
  exact (eulerCharacteristic_eq_of_iso k (π ≫ q) power).symm.trans
    ((eulerCharacteristic_pushforward_of_isAffineHom k π q V (inferInstance : V.IsCoherent) hG).symm.trans
      ((eulerCharacteristic_eq_of_iso k q e).trans (eulerCharacteristic_add_of_shortExact k q short)))

/-- The kernel of any retraction of the unit on this actual rank-two morphism
is the minus-two twist of the quadric hyperplane. -/
theorem traceKernelIsoMinusTwo [IsAlgClosed k] [CharZero k]
    (i : Q ⟶ AlgebraicGeometry.Proj (polyGrading k 4)) [IsClosedImmersion i]
    (F : polyGrading k 4 2) (nz : F.val ≠ 0) (eqn : i.ker = PanelG.quadricThreefoldIdeal k F)
    (dy : topologicalKrullDim Q = 3) (π : X ⟶ Q) [IsFinite π]
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s] (dx : topologicalKrullDim X = 3)
    (triangle : π ≫ i ≫ projToSpecCoeff k 4 = s)
    (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H] (anti : H ≅ sheafDual (canonicalBundle s))
    (ample : Scheme.Modules.IsAmple X H) (pol : doubleQuadricTwist i π 1 ≅ H)
    (five : Module.finrank k (globalSectionsOverField k s H) = 5)
    (rank : Stacks.Morphisms.IsFiniteLocallyFreeOfRank π 2)
    (τ : (Scheme.Modules.pushforward π).obj (doubleCoverStructure X) ⟶ doubleCoverStructure Q)
    (retract : doubleCoverUnitHom π ≫ τ = 𝟙 _) : Nonempty (kernel τ ≅ restrictedTwist i (-2)) := by
  subst s
  let T := restrictedTwist i
  let q := i ≫ projToSpecCoeff k 4
  letI invN := doubleCoverKernel_invertible π rank τ retract
  let hN := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ (kernel τ)).2 invN
  let hT (n : ℤ) := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ (T n)).2
    (doubleQuadricTwistInvertible i n)
  have onto := (surjective_restrictedHyperplane_iff_surjective_pullbackPicardHom i (hT 1)).2
    (PanelG.surjective_pullbackPicardHom_quadric i F nz eqn)
  obtain ⟨a,ha⟩ := onto (Q.picardClass (kernel τ) hN)
  change a • Q.picardClass (T 1) (hT 1) = Q.picardClass (kernel τ) hN at ha
  have cl : Q.picardClass (T a) (hT a) = a • Q.picardClass (T 1) (hT 1) :=
    (Stacks.SheafOfModules.pullbackPicardHom_picardClass i _
      (Stacks.PicardUFD.isInvertible_twistingSheaf k 4 a)).symm.trans
        (pullback_twistPicardHom_eq_zsmul i (hT 1) a)
  obtain ⟨e⟩ := (Q.picardClass_eq_iff (kernel τ) (T a) hN (hT a)).1 (ha.symm.trans cl.symm)
  let split := doubleCoverKernelSplitting π τ retract ≪≫
    biprod.mapIso (C := Q.Modules) (Iso.refl (doubleCoverStructure Q)) e
  have count := splitTwistEuler i π a split H pol
  obtain ⟨h0,h1,_,_⟩ := anticanonicalPolarizedEulerFour (π ≫ q) dx H anti ample
  rw [five] at h1
  have zero := count 0
  have one := count 1
  have formula := quadricTwistEuler i F nz eqn dy
  have f0 := formula 0
  have f1 := formula 1
  norm_num at f0 f1
  have atZero : linePowerEuler (π ≫ i ≫ projToSpecCoeff k 4) H 0 = 1 := h0
  have atOne : linePowerEuler (π ≫ i ≫ projToSpecCoeff k 4) H 1 = 5 := h1
  have zero' : (1 : ℤ) = 1 + embeddedTwistEuler i a := by
    simpa only [add_zero, f0] using (atZero.symm.trans zero)
  have bz : embeddedTwistEuler i a = 0 := by omega
  have q1 : embeddedTwistEuler i 1 = 5 := by omega
  have one' : (5 : ℤ) = 5 + embeddedTwistEuler i (a+1) := by
    simpa only [q1] using (atOne.symm.trans one)
  have bo : embeddedTwistEuler i (a+1) = 0 := by omega
  have za : (a+1)*(a+2)*(2*a+3) = 0 := by rw [← formula a,bz,mul_zero]
  have zb := formula (a+1)
  rw [bo,mul_zero] at zb
  have fixed : a = -2 := by
    rcases mul_eq_zero.mp za with h | h
    · rcases mul_eq_zero.mp h with h | h
      · obtain rfl : a = -1 := by omega
        norm_num at zb
      · omega
    · omega
  exact ⟨fixed ▸ e⟩

end FanoThreefolds.PanelE.LowGenus
