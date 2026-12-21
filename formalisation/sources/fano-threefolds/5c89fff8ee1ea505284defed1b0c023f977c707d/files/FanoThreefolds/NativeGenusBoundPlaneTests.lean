import FanoThreefolds.NativeGenusBoundLineSeparation
import FanoThreefolds.PanelBDegreeFiveCoordinateRing
import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.VeryAmpleLargeDegree

/-! Degree-two tests for the restricted subsystem on the exceptional plane. -/

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.ProjectiveFromSections (GeneratesStalks)

universe u

namespace FanoThreefolds.PanelE.GenusBound.Point

variable {k : Type u} [Field k] {P X Y T : Scheme.{u}}

private theorem pull_sub (f : X ⟶ Y) (M : Y.Modules)
    (s t : M.val.obj (op ⊤)) :
    pullbackSectionTop f M (s - t) = pullbackSectionTop f M s - pullbackSectionTop f M t :=
  map_sub _ _ _

private theorem compose_sections (i : T ⟶ X) (j : X ⟶ Y) (H : Y.Modules)
    (full : Function.Surjective (pullbackSectionTop j H))
    (onto : Function.Surjective (pullbackSectionTop i ((Scheme.Modules.pullback j).obj H))) :
    Function.Surjective (pullbackSectionTop (i ≫ j) H) := by
  let e := (Scheme.Modules.pullbackComp i j).app H
  intro y
  obtain ⟨a,ha⟩ := onto (e.inv.app ⊤ y)
  obtain ⟨b,hb⟩ := full a
  exact ⟨b,Scheme.Modules.inv_app_injective e (op ⊤)
    ((pullbackSectionTop_comp i j H b).trans ((congrArg (pullbackSectionTop i _) hb).trans ha))⟩

/-- The sections pulled back from the target need only span on the length-two tests.
The whole restricted system on the source can have more sections. -/
theorem immersion_of_test_composites [IsAlgClosed k]
    (p : P ⟶ Spec (.of k)) [IsProper p] (q : Y ⟶ Spec (.of k)) [IsSeparated q]
    (f : P ⟶ Y) (overk : f ≫ q = p) (H : Y.Modules) [Stacks.Ample.IsInvertibleModule Y H]
    (lift : ∀ (T : Scheme.{u}) (r : T ⟶ P), IsClosedImmersion r →
      IsZeroDimensionalOfDegree (r ≫ p) 2 → Function.Surjective (pullbackSectionTop (r ≫ f) H)) :
    IsClosedImmersion f := by
  let L := (Scheme.Modules.pullback f).obj H
  letI : Stacks.Ample.IsInvertibleModule P L := isInvertible_pullbackObj f H
  have sur (Z : Scheme.{u}) (r : Z ⟶ P) (cl : IsClosedImmersion r)
      (two : IsZeroDimensionalOfDegree (r ≫ p) 2)
      (w : Γ((Scheme.Modules.pullback r).obj L, ⊤)) :
      ∃ a : Γ(H, ⊤), pullbackSectionTop r L (pullbackSectionTop f H a) = w := by
    let e := (Scheme.Modules.pullbackComp r f).app H
    obtain ⟨a,ha⟩ := lift Z r cl two (e.hom.app ⊤ w)
    exact ⟨a,(pullbackSectionTop_comp r f H a).symm.trans
      ((congrArg (e.inv.app ⊤) ha).trans (Scheme.Modules.app_inv_app e ⊤ w))⟩
  refine isClosedImmersion_of_separatesClosedPoints_of_separatesTangentVectors f p q overk
    (M := H) (L := L) (Iso.refl L) (t := id) (ψ := pullbackSectionTop f H) (fun _ => rfl) ?_ ?_
  · intro x y hx hy hxy
    obtain ⟨Z,r,a,b,cl,two,ax,by',w,wa,wb⟩ := hasDegreeTwoPointPairs p L x y hx hy hxy
    obtain ⟨v,hv⟩ := sur Z r cl two w
    refine ⟨v,?_,?_⟩
    · rw [← vanishesAlong_congr_iff ax L (pullbackSectionTop f H v),
        vanishesAlong_comp_iff a r L (pullbackSectionTop f H v),hv]
      exact wa
    · rw [← vanishesAlong_congr_iff by' L (pullbackSectionTop f H v),
        vanishesAlong_comp_iff b r L (pullbackSectionTop f H v),hv]
      exact wb
  · intro x hx θ nz
    obtain ⟨cl,two,fail⟩ := hasDegreeTwoFatPoints p L x hx θ nz
    obtain ⟨s,t,eq,ne⟩ := Function.not_injective_iff.mp fail
    have sub : pullbackSectionTop (dualNumberClosedPoint P x)
        ((Scheme.Modules.pullback θ.val).obj L) (s-t) = 0 :=
      (pull_sub _ _ s t).trans (sub_eq_zero.mpr eq)
    obtain ⟨v,hv⟩ := sur _ θ.val cl two (s-t)
    refine ⟨v,?_,?_⟩
    · rw [← vanishesAlong_congr_iff θ.property.1 L (pullbackSectionTop f H v),
        vanishesAlong_comp_iff (dualNumberClosedPoint P x) θ.val L (pullbackSectionTop f H v),hv]
      exact sub
    · rw [VanishesAlong,hv]
      exact sub_ne_zero.mpr ne

private theorem finite_of_pair_rank (k : Type u) (V : Type*) [Field k] [AddCommGroup V]
    [Module k V] (rank : Module.finrank k V = 2) : Module.Finite k V :=
  Module.finite_of_finrank_pos (by rw [rank]; exact Nat.zero_lt_succ 1)

/-- A rank-three linear system has a nonzero equation containing any length-two
closed test, with factorization as scheme morphisms. -/
theorem test_line (p : P ⟶ Spec (.of k)) [IsProper p]
    (H : P.Modules) [Stacks.Ample.IsInvertibleModule P H]
    (rank : 3 ≤ Module.finrank k (globalSectionsOverField k p H))
    (r : T ⟶ P) [IsClosedImmersion r] (len : IsZeroDimensionalOfDegree (r ≫ p) 2) :
    ∃ v : Γ(H, ⊤), v ≠ 0 ∧ ∃ b : T ⟶ (zeroScheme P H v).subscheme,
      b ≫ (zeroScheme P H v).subschemeι = r := by
  let R := recognitionRestriction p H r
  have dr := recognitionPairSectionRank (r ≫ p) ((Scheme.Modules.pullback r).obj H) len
  letI : Module.Finite k (globalSectionsOverField k (r ≫ p) ((Scheme.Modules.pullback r).obj H)) :=
    finite_of_pair_rank k _ dr
  have noninj : ¬ Function.Injective R := by
    intro h
    have le := LinearMap.finrank_le_finrank_of_injective (f := R) h
    omega
  obtain ⟨a,b,eq,ne⟩ := Function.not_injective_iff.mp noninj
  have zero : R (a-b) = 0 := by rw [map_sub,eq,sub_self]
  exact ⟨a-b,sub_ne_zero.mpr ne,
    (pullbackSection_eq_zero_iff_factorsThrough_zeroScheme P H (a-b) r).mp
      ((pullbackGlobalSections_eq_pullbackSectionTop r H (a-b)).trans zero)⟩

private theorem separates_on_line [IsAlgClosed k] {C : Scheme.{u}}
    (p : C ⟶ Spec (.of k)) [IsProper p] [IsIntegral C] (d : topologicalKrullDim C = 1)
    (zero : genus p = 0) (G : C.Modules) [Stacks.Ample.IsInvertibleModule C G]
    (two : invertibleCurveDegree k p d.le G = 2) : SurjectsOnDegreeTwo p G := by
  letI := AlgebraicGeometry.isIso_globalSections_of_isAlgClosed k p
  let S : CohenMacaulayCurveSituation.{u} := { k := k, X := C, f := p, dimension_one := d }
  have bound : 2 * (genus p : ℤ) + 1 ≤ invertibleCurveDegree k p d.le G := by
    rw [zero,two]
    norm_num
  exact S.surjectsOnDegreeTwo_of_two_mul_genus_add_one_le G bound

/-- Completeness on each line implies separation on the plane, with no
surjectivity hypothesis on the system restricted to the full plane. -/
theorem plane_tests [IsAlgClosed k]
    (q : X ⟶ Spec (.of k)) [IsProper q] (i : P ⟶ X) [IsClosedImmersion i]
    (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (H : P.Modules) [Stacks.Ample.IsInvertibleModule P H]
    (rank : 3 ≤ Module.finrank k (globalSectionsOverField k (i ≫ q) H))
    (lines : ∀ v : Γ(H, ⊤), v ≠ 0 →
      let D := zeroScheme P H v
      let b := D.subschemeι ≫ i
      IsIntegral D.subscheme ∧ ∃ d : topologicalKrullDim D.subscheme = 1,
        genus (b ≫ q) = 0 ∧
        invertibleCurveDegree k (b ≫ q) d.le ((Scheme.Modules.pullback b).obj A) = 2 ∧
        Function.Surjective (pullbackSectionTop b A))
    (r : T ⟶ P) [IsClosedImmersion r] (len : IsZeroDimensionalOfDegree (r ≫ i ≫ q) 2) :
    Function.Surjective (pullbackSectionTop (r ≫ i) A) := by
  obtain ⟨v,nz,u,fac⟩ := test_line (i ≫ q) H rank r len
  let D := zeroScheme P H v
  let b := D.subschemeι ≫ i
  letI : IsClosedImmersion b := inferInstanceAs (IsClosedImmersion (D.subschemeι ≫ i))
  letI : IsProper (b ≫ q) := inferInstance
  obtain ⟨integral,d,zero,two,onto⟩ := lines v nz
  letI : IsIntegral D.subscheme := integral
  letI : IsClosedImmersion (u ≫ D.subschemeι) := fac.symm ▸ inferInstanceAs (IsClosedImmersion r)
  letI : IsClosedImmersion u := IsClosedImmersion.of_comp_isClosedImmersion u D.subschemeι
  have comp : u ≫ b = r ≫ i := by
    unfold b
    rw [← Category.assoc,fac]
  have length : IsZeroDimensionalOfDegree (u ≫ b ≫ q) 2 := by
    rw [← Category.assoc,comp,Category.assoc]
    exact len
  have all := separates_on_line (b ≫ q) d zero ((Scheme.Modules.pullback b).obj A) two
  rw [← comp]
  exact compose_sections u b A onto (all T u inferInstance length)

/-- The resulting map of the plane itself, into the same target, is a closed immersion. -/
theorem plane_immersion [IsAlgClosed k]
    (q : X ⟶ Spec (.of k)) [IsProper q] (i : P ⟶ X) [IsClosedImmersion i]
    (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (j : X ⟶ Y) (s : Y ⟶ Spec (.of k)) [IsSeparated s] (tr : j ≫ s = q)
    (L : Y.Modules) [Stacks.Ample.IsInvertibleModule Y L]
    (pol : (Scheme.Modules.pullback j).obj L ≅ A)
    (full : Function.Surjective (pullbackSectionTop j L))
    (tests : ∀ (T : Scheme.{u}) (r : T ⟶ P), IsClosedImmersion r →
      IsZeroDimensionalOfDegree (r ≫ i ≫ q) 2 →
      Function.Surjective (pullbackSectionTop (r ≫ i) A)) : IsClosedImmersion (i ≫ j) := by
  apply immersion_of_test_composites (i ≫ q) s (i ≫ j) (by rw [Category.assoc,tr]) L
  intro T r cl len
  rw [← Category.assoc]
  exact compose_sections (r ≫ i) j L full
    (PanelB.degreeFiveRestrictionSurjectiveOfIso (r ≫ i) pol.symm (tests T r cl len))

end FanoThreefolds.PanelE.GenusBound.Point
