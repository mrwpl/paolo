import FanoThreefolds.QuadricsRegularCurve
import StacksFrontier.AlgebraicGeometry.Constructions.GeneratingSectionsRestrict

/-!
UNCOMPILED. Exact restriction maps in every integral tensor degree.
These lemmas do not assume a smooth first member or global generation of H.
They expose the useful generic part of the private cut helpers already used by
RecognitionSectionsCurve / QuadricsRegularCurve. Only the coordinator may check them.
-/

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Stacks.Ample (tensorPowModule tensorPowModuleOneIso tensorPowModuleAddIso)
universe u

namespace FanoThreefolds.DegreeOneResume

attribute [local instance] FanoThreefolds.recognitionDivisorInvertible

@[instance_reducible] noncomputable local instance restrictionMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

private noncomputable def powerStep {Y : Scheme.{u}} (L : Y.Modules)
    [Stacks.Ample.IsInvertibleModule Y L] (n : ℤ) :
    tensorPowModule Y L (n-1) ⊗ L ≅ tensorPowModule Y L n :=
  whiskerLeftIso _ (tensorPowModuleOneIso Y L).symm ≪≫ tensorPowModuleAddIso Y L (n-1) 1 ≪≫
    eqToIso (congrArg (tensorPowModule Y L) (sub_add_cancel n 1))

theorem restrictionSurjectiveOfIso {X Y : Scheme.{u}} (i : Y ⟶ X)
    {L N : X.Modules} (e : L ≅ N)
    (h : Function.Surjective (pullbackGlobalSections i L)) :
    Function.Surjective (pullbackGlobalSections i N) := by
  let q := (Scheme.Modules.pullback i).mapIso e
  intro t
  obtain ⟨a,ha⟩ := h (q.inv.app ⊤ t)
  refine ⟨e.hom.app ⊤ a,?_⟩
  rw [pullbackGlobalSections_eq_pullbackSectionTop]
  refine (pullbackSectionTop_naturality i e.hom a).symm.trans ?_
  rw [← pullbackGlobalSections_eq_pullbackSectionTop,ha]
  exact Scheme.Modules.hom_app_inv_app q _ _

/-- The actual degree-n section restriction is onto when H¹ of the preceding
twist vanishes. Its target is the pullback of that very degree-n line bundle. -/
theorem regularPowerRestrictionSurjective {k : Type u} [Field k] {Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) [IsProper p] (L : Y.Modules)
    [Stacks.Ample.IsInvertibleModule Y L] (t : L.sections)
    (reg : IsRegularSection Y.sheaf.obj Y.ringCatSheaf.property t) (n : ℤ)
    (van : Subsingleton (cohomologyOverField k p (tensorPowModule Y L (n-1)) 1)) :
    let i := (zeroScheme Y L (t.eval (op ⊤))).subschemeι
    Function.Surjective (pullbackGlobalSections i (tensorPowModule Y L n)) := by
  intro i
  let A := tensorPowModule Y L (n-1)
  let B := A ⊗ L
  let g := (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app B
  obtain ⟨w,seq⟩ := shortExact_zeroScheme_twist_of_isRegularSection Y L t reg A
  obtain ⟨δ,_,_,exact₂,_⟩ := exists_cohomologyOverField_longExactSequence k p seq
  have onto : Function.Surjective (cohomologyOverFieldMap k p g 0).hom :=
    fun y => (exact₂ 0 y).mp (van.elim _ _)
  have sections : Function.Surjective (pullbackGlobalSections i B) := by
    rw [pullbackGlobalSections_eq_unit]
    exact (surjective_cohomologyOverFieldMap_zero_iff k p g).mp onto
  exact restrictionSurjectiveOfIso i (powerStep L n) sections

/-- Cohomology in any degree on the actual Cartier member follows from the
two adjacent ambient vanishings. The bundle on the member is the genuine pullback. -/
theorem regularPowerCutCohomologyZero {k : Type u} [Field k] {Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) [IsProper p] (L : Y.Modules)
    [Stacks.Ample.IsInvertibleModule Y L] (t : L.sections)
    (reg : IsRegularSection Y.sheaf.obj Y.ringCatSheaf.property t) (n : ℤ) (q : ℕ)
    (vanB : Subsingleton (cohomologyOverField k p (tensorPowModule Y L n) q))
    (vanA : Subsingleton (cohomologyOverField k p (tensorPowModule Y L (n-1)) (q+1))) :
    let D := zeroScheme Y L (t.eval (op ⊤))
    let i := D.subschemeι
    let G := (Scheme.Modules.pullback i).obj L
    letI := isInvertible_pullbackObj i L
    Subsingleton (cohomologyOverField k (i ≫ p) (tensorPowModule D.subscheme G n) q) := by
  intro D i G
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i L
  let A := tensorPowModule Y L (n-1)
  let B := tensorPowModule Y L n
  let C := tensorPowModule D.subscheme G n
  let e := powerStep L n
  let b := Stacks.AlgebraicGeometry.HyperplaneTwistSequence.pullbackTensorPowModuleIntIso i L n
  obtain ⟨w,seq⟩ := shortExact_zeroScheme_twist_of_isRegularSection Y L t reg A
  let S := ShortComplex.mk _ _ w
  let mapToCut := (Scheme.Modules.pushforward i).mapIso ((Scheme.Modules.pullback i).mapIso e ≪≫ b)
  let f : A ⟶ B := S.f ≫ e.hom
  let g : B ⟶ (Scheme.Modules.pushforward i).obj C := e.inv ≫ S.g ≫ mapToCut.hom
  have fg : f ≫ g = 0 := by
    change (S.f ≫ e.hom) ≫ e.inv ≫ S.g ≫ mapToCut.hom = 0
    rw [Category.assoc,e.hom_inv_id_assoc,← Category.assoc,S.zero,Limits.zero_comp]
  have ex : (ShortComplex.mk f g fg).ShortExact := ShortComplex.shortExact_of_iso (S₁ := S)
    (ShortComplex.isoMk (Iso.refl _) e mapToCut (by simp [f]) (by simp [g])) seq
  obtain ⟨δ,_,_,exact₂,_⟩ := exists_cohomologyOverField_longExactSequence k p ex
  have onto : Function.Surjective (cohomologyOverFieldMap k p g q).hom :=
    fun y => (exact₂ q y).mp (vanA.elim _ _)
  apply (cohomologyOverFieldPushforwardIsoOfIsClosedImmersion k i p C q).toLinearEquiv.toEquiv.subsingleton_congr.mpr
  refine ⟨fun a b => ?_⟩
  obtain ⟨x,rfl⟩ := onto a
  obtain ⟨y,rfl⟩ := onto b
  exact congrArg (cohomologyOverFieldMap k p g q).hom (vanB.elim x y)

/-- Intermediate cohomology vanishes for every integral twist of the actual
index-two polarization. This does not use its cube, Picard group, or a model. -/
theorem indexTwoIntermediateCohomology {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (ample : Scheme.Modules.IsAmple X H)
    (square : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
    (n : ℤ) (q : ℕ) (hq0 : q ≠ 0) (hq3 : q ≠ 3) :
    Subsingleton (cohomologyOverField k s (tensorPowModule X H n) q) := by
  by_cases hn : 0 ≤ n
  · let m := n.toNat + 2
    have hm : (m : ℤ) - 2 = n := by dsimp [m]; omega
    have pos := Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple H m
      (by dsimp [m]; omega) ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X H).mp ample)
    let e := (recognitionCanonicalTensorPowerIso s hd H square (m : ℤ)).some ≪≫
      eqToIso (congrArg (tensorPowModule X H) hm)
    exact recognitionCanonicalTwistVanishing s hd _ pos e q (Nat.pos_of_ne_zero hq0)
  · let m := (-n).toNat
    have hm : 0 < m := by dsimp [m]; omega
    have hn' : -(m : ℤ) = n := by dsimp [m]; omega
    have pos := Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple H m hm
      ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X H).mp ample)
    let e := eqToIso (congrArg (tensorPowModule X H) hn'.symm) ≪≫
      (recognitionInversePowerIsoDual H m).some
    exact recognitionNegativeCohomology s hd _ pos e q hq3

/-- Both successive restrictions of every integral twist are genuinely onto.
The equality of natural tensor powers with the section-ring grading still has
to be transported by the standard pullback power isomorphisms. -/
theorem indexTwoRegularPairAllRestrictions {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (ample : Scheme.Modules.IsAmple X H)
    (square : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
    (t : H.sections) (reg : IsRegularSection X.sheaf.obj X.ringCatSheaf.property t) :
    let D := zeroScheme X H (t.eval (op ⊤))
    let i := D.subschemeι
    let G := (Scheme.Modules.pullback i).obj H
    letI := isInvertible_pullbackObj i H
    ∀ z : G.sections, IsRegularSection D.subscheme.sheaf.obj D.subscheme.ringCatSheaf.property z →
      let j := (zeroScheme D.subscheme G (z.eval (op ⊤))).subschemeι
      ∀ n : ℤ,
        Function.Surjective (pullbackGlobalSections i (tensorPowModule X H n)) ∧
        Function.Surjective (pullbackGlobalSections j (tensorPowModule D.subscheme G n)) := by
  intro D i G
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i H
  let p := i ≫ s
  letI : IsProper p := inferInstanceAs (IsProper (D.subschemeι ≫ s))
  intro z hz j n
  have vanish (a : ℤ) (q : ℕ) (hq0 : q ≠ 0) (hq3 : q ≠ 3) :=
    indexTwoIntermediateCohomology s hd H ample square a q hq0 hq3
  constructor
  · exact regularPowerRestrictionSurjective s H t reg n (vanish (n-1) 1 (by decide) (by decide))
  · exact regularPowerRestrictionSurjective p G z hz n
      (regularPowerCutCohomologyZero s H t reg (n-1) 1
        (vanish (n-1) 1 (by decide) (by decide))
        (vanish (n-1-1) 2 (by decide) (by decide)))

end FanoThreefolds.DegreeOneResume
