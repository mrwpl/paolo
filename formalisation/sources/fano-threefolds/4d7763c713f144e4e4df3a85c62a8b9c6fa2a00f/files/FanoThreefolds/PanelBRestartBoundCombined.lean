import FanoThreefolds.CubicIndex
import StacksFrontier.AlgebraicGeometry.AmplePositivePower.Basic
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.Positivity
import FanoThreefolds.QuadricsNumerics
import FanoThreefolds.CubicNumericalPicard
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import MMP.AlgebraicGeometry.Intersection.EulerPolynomialGenericRank
import FanoThreefolds.IntrinsicFixedDivisors
import MMP.AlgebraicGeometry.Positivity.NakaiMoishezonKleiman
import Mathlib.Algebra.Polynomial.Roots
import FanoThreefolds.PanelBRemainingProposals

section BoundRootsScope

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.Ample (tensorPowModule tensorPowModuleAddIso tensorPowModuleOneIso)
open Stacks.SheafOfModules (schemeTensor schemeTensorPower)

universe u

namespace FanoThreefolds.PanelB.DegreeBound

@[instance_reducible] noncomputable local instance boundMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

private theorem lineOfInv (X : Scheme.{u}) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H] :
    Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H :=
  (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 inferInstance

/-- Match the actual powers in the positive-power ampleness theorem with the
additive integer action on the integral Picard group, including negative exponents. -/
theorem amplePower_picardClass {X : Scheme.{u}} (H : X.Modules)
    [Stacks.Ample.IsInvertibleModule X H] (r : ℤ) :
    X.picardClass (tensorPowModule X H r) (lineOfInv X _) =
      r • X.picardClass H (lineOfInv X H) := by
  let P := tensorPowModule X H
  let c (n : ℤ) := X.picardClass (P n) (lineOfInv X (P n))
  have hadd (a b : ℤ) : c (a + b) = c a + c b := by
    exact ((X.picardClass_eq_iff (P (a+b)) (schemeTensor X (P a) (P b)) _ _).2
      ⟨(tensorPowModuleAddIso X H a b).symm⟩).trans
        (Stacks.SheafOfModules.picardClass_schemeTensor X _ _ (lineOfInv X _) (lineOfInv X _))
  let f : ℤ →+ X.picardGroup := AddMonoidHom.mk' c hadd
  have h1 : f 1 = X.picardClass H (lineOfInv X H) :=
    (X.picardClass_eq_iff (P 1) H _ _).2 ⟨tensorPowModuleOneIso X H⟩
  change f r = _
  calc
    f r = f (r • (1 : ℤ)) := congrArg f (by simp)
    _ = r • f 1 := map_zsmul f r (1 : ℤ)
    _ = _ := congrArg (fun x : X.picardGroup => r • x) h1

theorem ample_of_positive_picard_root {X : Scheme.{u}} (A H : X.Modules)
    [Stacks.Ample.IsInvertibleModule X A] [Stacks.Ample.IsInvertibleModule X H]
    (a : Scheme.Modules.IsAmple X A) (r : ℤ) (hr : 0 < r)
    (root : X.picardClass A (lineOfInv X A) = r • X.picardClass H (lineOfInv X H)) :
    Scheme.Modules.IsAmple X H := by
  lift r to ℕ using hr.le
  have h : 1 ≤ r := by exact_mod_cast hr
  obtain ⟨e⟩ := (X.picardClass_eq_iff A (tensorPowModule X H (r : ℤ)) _ _).1
    (root.trans (amplePower_picardClass H _).symm)
  refine (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X H).2
    ((Stacks.AmplePositivePower.isAmple_iff_isAmple_tensorPowModule H r h).2 ?_)
  exact (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X _).1
    (Scheme.Modules.isAmple_of_iso e a)

theorem tensor_square_of_picard_root {X : Scheme.{u}} (A H : X.Modules)
    (a : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf A)
    (h : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H)
    (eq : X.picardClass A a = (2 : ℤ) • X.picardClass H h) :
    Nonempty (A ≅ H ⊗ H) := by
  apply (X.picardClass_eq_iff A (schemeTensor X H H) a
    (Stacks.SheafOfModules.isInvertible_schemeTensor X H H h h)).1
  exact eq.trans ((two_zsmul _).trans
    (Stacks.SheafOfModules.picardClass_schemeTensor X H H h h).symm)

/-- From literal divisibility by two in the integral Picard group one obtains
an ample square root as an actual invertible sheaf. This argument applies even
when no numerical Picard-number hypothesis is available. -/
theorem exists_actual_ample_square_root {X : Scheme.{u}} (A : X.Modules)
    [Stacks.Ample.IsInvertibleModule X A]
    (a : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf A)
    (ample : Scheme.Modules.IsAmple X A)
    (div : ∃ l : X.picardGroup, X.picardClass A a = (2 : ℤ) • l) :
    ∃ (H : X.Modules) (h : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H)
      (i : Stacks.Ample.IsInvertibleModule X H), letI := i
      Scheme.Modules.IsAmple X H ∧ Nonempty (A ≅ H ⊗ H) := by
  obtain ⟨l,hl⟩ := div
  obtain ⟨H,h,rfl⟩ := Stacks.SheafOfModules.exists_picardClass_eq X.presheaf X.ringCatIsSheaf l
  letI i : Stacks.Ample.IsInvertibleModule X H :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).1 h
  exact ⟨H,h,i,ample_of_positive_picard_root A H ample 2 (by decide) hl,
    tensor_square_of_picard_root A H a h hl⟩

/-- Positivity and the section formula give the degree lower bound and
the conventional Delta-genus for every smooth polarized index-two threefold. -/
theorem lower_bound_and_delta {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (ample : Scheme.Modules.IsAmple X H) (sq : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H)) :
    let d := selfIntersectionNumber k s (𝟙 X) 3 hd.le H
    1 ≤ d ∧ 3 + d - (Module.finrank k (globalSectionsOverField k s H) : ℤ) = 1 := by
  have pos := selfIntersectionNumber_pos k s (𝟙 X) 3 hd H ample
  have count := indexTwoSectionCount s hd H ample sq
  dsimp only
  constructor <;> omega

end FanoThreefolds.PanelB.DegreeBound
end BoundRootsScope

section BoundDegreesScope

open CategoryTheory AlgebraicGeometry
open MMP.Mori (ProperCurve OneCycle NumericalCurveClasses)

universe u

namespace FanoThreefolds.PanelB.DegreeBound

variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProper s]

/-- Integer evaluation of an arbitrary Picard class on the actual proper integral curve. -/
noncomputable def curvePicardDegree (C : ProperCurve s) : X.picardGroup →+ ℤ :=
  ((picardIntersection k s C.ι 1 C.dim_le).toLinearMap (fun _ => 0) 0).toAddMonoidHom

theorem curvePicardDegree_class (C : ProperCurve s) (L : X.Modules)
    [l : Stacks.Ample.IsInvertibleModule X L] :
    curvePicardDegree s C (X.picardClass L l) = C.degree k L := by
  let x := X.picardClass L l
  let B := picardIntersection k s C.ι 1 C.dim_le
  have same : Function.update (fun _ : Fin 1 => (0 : X.picardGroup)) 0 x = fun _ => x := by
    funext j
    obtain rfl := Subsingleton.elim j (0 : Fin 1)
    simp
  change B (Function.update (fun _ => 0) 0 x) = _
  rw [same]
  exact (picardIntersection_picardClass k s C.ι 1 C.dim_le (fun _ => L)).trans
    (intersectionNumber_one_eq_invertibleCurveDegree k s C.ι C.dim_le L)

/-- On a scheme of numerical Picard number one, evaluation on any curve of positive
ample degree detects numerical triviality of *every* integral Picard class. -/
theorem degrees_vanish_of_one_curve {A : X.Modules}
    [Stacks.Ample.IsInvertibleModule X A] (amp : Scheme.Modules.IsAmple X A)
    (rho : MMP.Mori.picardNumber s = 1) (C : ProperCurve s)
    (x : X.picardGroup) (h : curvePicardDegree s C x = 0) :
    ∀ D : ProperCurve s, curvePicardDegree s D x = 0 := by
  let z := OneCycle.numericalClass s (C.cycle ℝ)
  have high : 0 < C.degree k A := properCurve_degree_pos_of_ample s A C amp
  have zne : z ≠ 0 := by
    intro hz
    have val : NumericalCurveClasses.degree s A z = (C.degree k A : ℝ) :=
      OneCycle.degree_cycle ℝ A C
    rw [hz, map_zero] at val
    exact (ne_of_gt high) (by exact_mod_cast val.symm)
  have rank : Module.rank ℝ (NumericalCurveClasses s) = 1 := Cardinal.toENat_eq_one.mp rho
  have dim := Module.rank_eq_one_iff_finrank_eq_one.mp rank
  obtain ⟨L,hL,rfl⟩ := Stacks.SheafOfModules.exists_picardClass_eq X.presheaf X.ringCatIsSheaf x
  letI : Stacks.Ample.IsInvertibleModule X L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).1 hL
  have zeroC : C.degree k L = 0 := (curvePicardDegree_class s C L).symm.trans h
  have hz : NumericalCurveClasses.degree s L z = 0 :=
    (OneCycle.degree_cycle ℝ L C).trans (by exact_mod_cast zeroC)
  intro D
  have wd := OneCycle.degree_cycle ℝ L D
  obtain ⟨a,ha⟩ := exists_smul_eq_of_finrank_eq_one dim zne (OneCycle.numericalClass s (D.cycle ℝ))
  have wzero : NumericalCurveClasses.degree s L (OneCycle.numericalClass s (D.cycle ℝ)) = 0 := by
    rw [← ha, map_smul, hz, smul_zero]
  exact (curvePicardDegree_class s D L).trans (by
    exact_mod_cast (show (D.degree k L : ℝ) = 0 from wd.symm.trans wzero))

/-- Once zero numerical line bundles are shown trivial, the actual rank-one
Picard group embeds in ℤ by the degree on a single proper curve. -/
theorem curvePicardDegree_injective_of_numerical_kernel {A : X.Modules}
    [Stacks.Ample.IsInvertibleModule X A] (amp : Scheme.Modules.IsAmple X A)
    (rho : MMP.Mori.picardNumber s = 1) (C : ProperCurve s)
    (kernel : ∀ x : X.picardGroup, (∀ D : ProperCurve s, curvePicardDegree s D x = 0) → x = 0) :
    Function.Injective (curvePicardDegree s C) := by
  intro x y xy
  apply sub_eq_zero.mp
  exact kernel _ (degrees_vanish_of_one_curve s amp rho C _ (by rw [map_sub, xy, sub_self]))

/-- A nonzero subgroup of the additive integers has a unique positive orientation.
Any element of positive evaluation is a positive multiple of an actual integral basis. -/
theorem exists_oriented_generator {P : Type*} [AddCommGroup P] (e : P →+ ℤ)
    (inj : Function.Injective e) (x : P) (pos : 0 < e x) :
    ∃ (v : P) (r : ℤ), Function.Bijective (zmultiplesHom P v) ∧ 0 < r ∧ x = r • v := by
  letI : IsAddCyclic P := isAddCyclic_of_injective e inj
  obtain ⟨v,full⟩ := IsAddCyclic.exists_zsmul_surjective (G := P)
  obtain ⟨r,hr⟩ := full x
  have val : r * e v = e x := by
    simpa only [map_zsmul, zsmul_eq_mul, Int.cast_id] using congrArg e hr
  have nz : e v ≠ 0 := by intro zero; rw [zero,mul_zero] at val; omega
  have mul_inj (a : P) (ha : e a ≠ 0) : Function.Injective (zmultiplesHom P a) := by
    intro i j hij
    change i • a = j • a at hij
    have eq : i * e a = j * e a := by
      simpa only [map_zsmul, zsmul_eq_mul, Int.cast_id] using congrArg e hij
    exact mul_right_cancel₀ ha eq
  by_cases h : 0 < r
  · exact ⟨v,r,⟨mul_inj v nz,full⟩,h,hr.symm⟩
  · have nr : r ≠ 0 := by intro zero; rw [zero,zero_mul] at val; omega
    have allneg : Function.Surjective (zmultiplesHom P (-v)) := by
      intro y
      obtain ⟨b,hb⟩ := full y
      exact ⟨-b, by change (-b) • (-v) = y; simpa using hb⟩
    exact ⟨-v,-r,⟨mul_inj _ (by simpa using nz),allneg⟩,by omega, by simpa using hr.symm⟩

end FanoThreefolds.PanelB.DegreeBound
end BoundDegreesScope

section BoundIntersectionScope

open AlgebraicGeometry CategoryTheory
open MMP.Mori (ProperCurve)

universe u

namespace FanoThreefolds.PanelB.DegreeBound

variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProper s]

/-- In the actual integral Picard intersection form, a numerically trivial
argument annihilates a mixed intersection in *any* slot. -/
theorem mixed_zero_of_curve_degrees {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (n : ℕ) (hd : topologicalKrullDim Z ≤ (n+1 : ℕ)) (q : Fin (n+1) → X.picardGroup)
    (j : Fin (n+1)) (vanishes : ∀ C : ProperCurve s, curvePicardDegree s C (q j) = 0) :
    picardIntersection k s i (n+1) hd q = 0 := by
  classical
  let σ : Equiv.Perm (Fin (n+1)) := Equiv.swap 0 j
  let L (a : Fin (n+1)) : X.Modules := picardRep (q (σ a))
  letI (a : Fin (n+1)) : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L a) :=
    isInvertible_picardRep _
  have hz (C : ProperCurve s) : C.degree k (L 0) = 0 := by
    rw [← curvePicardDegree_class s C (L 0)]
    change curvePicardDegree s C (X.picardClass (picardRep (q (σ 0))) _) = 0
    exact (congrArg (curvePicardDegree s C) (picardClass_picardRep (q (σ 0)))).trans
      (by simpa [σ] using vanishes C)
  have zero := MMP.Mori.sheafIntersectionNumber_eq_zero_of_degree_eq_zero k s i n hd L hz
  rw [MMP.Mori.Snapper.sheafIntersectionNumber_eq_intersectionNumber] at zero
  exact (intersectionNumber_comp_perm k s i (n+1) hd (fun a => picardRep (q a)) σ).symm.trans zero

/-- Adding a numerically trivial Picard class preserves the top degree
on every positive-dimensional closed subscheme, including singular ones. -/
theorem numericalTwist_topIntersection {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (n : ℕ) (hd : topologicalKrullDim Z ≤ (n+1 : ℕ)) (a l : X.picardGroup)
    (vanishes : ∀ C : ProperCurve s, curvePicardDegree s C l = 0) :
    picardIntersection k s i (n+1) hd (fun _ => a+l) =
      picardIntersection k s i (n+1) hd (fun _ => a) := by
  classical
  let B := picardIntersection k s i (n+1) hd
  let m : Fin (n+1) → X.picardGroup := fun _ => l
  let p : Fin (n+1) → X.picardGroup := fun _ => a
  have eq : (fun _ : Fin (n+1) => a+l) = m+p := by funext j; exact add_comm _ _
  change B _ = B p
  rw [eq,B.map_add_univ]
  rw [Finset.sum_eq_single (∅ : Finset (Fin (n+1)))]
  · simp
  · intro T _ hn
    obtain ⟨j,hj⟩ := Finset.nonempty_iff_ne_empty.mpr hn
    apply mixed_zero_of_curve_degrees s i n hd _ j
    intro C
    simpa [Finset.piecewise, hj,m] using vanishes C
  · simp

end FanoThreefolds.PanelB.DegreeBound
end BoundIntersectionScope

section BoundNakaiScope

open CategoryTheory AlgebraicGeometry Opposite
open MMP.Mori (ProperCurve)

universe u

namespace FanoThreefolds.PanelB.DegreeBound

variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))

/-- On a projective variety over the original field, ampleness is unchanged by
twisting with an integral Picard class of degree zero on all actual curves. -/
theorem ample_of_curveEquivalent {A L : X.Modules} [ha : Stacks.Ample.IsInvertibleModule X A]
    [hl : Stacks.Ample.IsInvertibleModule X L] [IsProjectiveVariety k s]
    (amp : Scheme.Modules.IsAmple X A)
    (same : ∀ C : ProperCurve s, C.degree k L = C.degree k A) :
    Scheme.Modules.IsAmple X L := by
  apply (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X L).2
  apply MMP.Mori.isAmple_of_sheafSelfIntersectionNumber_pos_of_dim_pos k s
    ((isProjectiveVariety_iff_isProjective k s).1 inferInstance) L
  intro Z i _ _ n hd hn
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  let a := X.picardClass A ha
  let l := X.picardClass L hl
  have num (C : ProperCurve s) : curvePicardDegree s C (l - a) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr ((curvePicardDegree_class s C L).trans
      ((same C).trans (curvePicardDegree_class s C A).symm))
  have eqn := numericalTwist_topIntersection s i n hd.le a (l-a) num
  rw [show a + (l-a) = l from (add_comm _ _).trans (sub_add_cancel _ _)] at eqn
  change picardIntersection k s i _ _ (fun _ => X.picardClass L hl) =
    picardIntersection k s i _ _ (fun _ => X.picardClass A ha) at eqn
  have equi : intersectionNumber k s i (n+1) hd.le (fun _ => L) =
      intersectionNumber k s i (n+1) hd.le (fun _ => A) :=
    (picardIntersection_picardClass k s i (n+1) hd.le (fun _ => L)).symm.trans
      (eqn.trans (picardIntersection_picardClass k s i (n+1) hd.le (fun _ => A)))
  unfold MMP.Mori.sheafSelfIntersectionNumber
  rw [MMP.Mori.Snapper.sheafIntersectionNumber_eq_intersectionNumber,equi]
  exact selfIntersectionNumber_pos k s i (n+1) hd A amp

/-- A nonzero section of a numerically trivial line on a proper integral
threefold with an ample line trivializes its Picard class. The zero-scheme
argument uses intersection with the square of the *actual* ample bundle. -/
theorem trivial_class_of_section {A L : X.Modules} [IsProper s] [IsIntegral X]
    [ha : Stacks.Ample.IsInvertibleModule X A] [hl : Stacks.Ample.IsInvertibleModule X L]
    (hd : topologicalKrullDim X = 3) (amp : Scheme.Modules.IsAmple X A)
    (zero : ∀ C : ProperCurve s, curvePicardDegree s C (X.picardClass L hl) = 0)
    (v : Γ(L, ⊤)) (nv : v ≠ 0) : X.picardClass L hl = 0 := by
  let t := Stacks.SheafOfModules.sectionsOfTop L v
  have ht : t.eval (op ⊤) = v := Stacks.SheafOfModules.sectionsOfTop_eval_top L v
  have reg := isRegularSection_of_eval_top_ne_zero L t (ht.trans_ne nv)
  let D := zeroScheme X L (t.eval (op ⊤))
  letI hD : Stacks.Divisors.IsEffectiveCartierDivisor D :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X L t).2 reg
  have represented : Stacks.Divisors.picardClass D = X.picardClass L hl :=
    (X.picardClass_eq_iff _ _ _ _).2 ⟨(invertibleSheafIsoZeroSchemeOfIsRegularSection L t reg).symm⟩
  have empty : ¬(D.support : Set X).Nonempty := by
    intro nonempty
    have pos := fixedDivisor_ampleSquare_positive s hd A amp D nonempty
    let q : Fin 3 → X.picardGroup := ![Stacks.Divisors.picardClass D,X.picardClass A ha,X.picardClass A ha]
    have vanished := mixed_zero_of_curve_degrees s (𝟙 X) 2 hd.le q 0 (fun C => by
      change curvePicardDegree s C (Stacks.Divisors.picardClass D) = 0
      rw [represented]
      exact zero C)
    exact (ne_of_gt pos) vanished
  have top : D = ⊤ := (Scheme.IdealSheafData.support_eq_bot_iff D).1
    (SetLike.coe_injective (Set.not_nonempty_iff_eq_empty.mp empty))
  exact represented.symm.trans ((Stacks.Divisors.picardClass_congr top).trans Stacks.Divisors.picardClass_top)

end FanoThreefolds.PanelB.DegreeBound
end BoundNakaiScope

section BoundKernelScope

open CategoryTheory AlgebraicGeometry MonoidalCategory
open MMP.Mori (ProperCurve)
open Stacks.Ample (tensorPowModule tensorPowModuleZeroIso tensorPowModuleOneIso)
open Stacks.SheafOfModules (schemeTensor)

universe u

namespace FanoThreefolds.PanelB.DegreeBound

@[instance_reducible] noncomputable local instance kernelMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [hX : IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3)
    [anti : Stacks.Ample.IsInvertibleModule X (sheafDual (canonicalBundle s))]
    (amp : Scheme.Modules.IsAmple X (sheafDual (canonicalBundle s)))

include hd amp in
theorem higher_vanishing_for_numerically_trivial (N : X.Modules)
    [hN : Stacks.Ample.IsInvertibleModule X N]
    (triv : ∀ C : ProperCurve s, curvePicardDegree s C (X.picardClass N hN) = 0)
    (q : ℕ) (pos : 0 < q) : Subsingleton (cohomologyOverField k s N q) := by
  let W := canonicalBundle s
  let A := sheafDual W
  let T := schemeTensor X A N
  letI : MMP.Mori.IsVariety k s := hX.toIsVariety
  letI : SmoothOfRelativeDimension 3 s := MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 hd
  letI w : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf W :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ W).2
      (Stacks.Discriminant.isInvertible_relativeDifferentialForms s 3)
  let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 anti
  let l := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ N).2 hN
  let t := Stacks.SheafOfModules.isInvertible_schemeTensor X A N a l
  letI : Stacks.Ample.IsInvertibleModule X T :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ T).1 t
  have twist : X.picardClass T t = X.picardClass A a + X.picardClass N l :=
    Stacks.SheafOfModules.picardClass_schemeTensor X A N a l
  have positive : Scheme.Modules.IsAmple X T := by
    apply ample_of_curveEquivalent s amp
    intro C
    rw [← curvePicardDegree_class s C T, ← curvePicardDegree_class s C A, twist, map_add, triv, add_zero]
  let ev : A ⊗ W ≅ 𝟙_ X.Modules :=
    @asIso _ _ _ _ (Stacks.SheafOfModules.evaluation X.presheaf X.ringCatSheaf.2 W)
      (Stacks.SheafOfModules.Invertible.isIso_evaluation X.presheaf X.ringCatSheaf.2 W)
  have neg := Stacks.SheafOfModules.picardClass_eq_neg_of_isTrivial_tensorSheaf X A W a w
    (Stacks.SheafOfModules.isInvertible_schemeTensor X A W a w) ⟨ev⟩
  let ωT := Stacks.SheafOfModules.isInvertible_schemeTensor X W T w t
  have idclass : X.picardClass (schemeTensor X W T) ωT = X.picardClass N l := by
    have neg' : X.picardClass W w = -X.picardClass A a := neg
    calc
      _ = X.picardClass W w + X.picardClass T t :=
        Stacks.SheafOfModules.picardClass_schemeTensor X W T w t
      _ = X.picardClass N l := by rw [neg',twist,neg_add_cancel_left]
  obtain ⟨iso⟩ := (X.picardClass_eq_iff (schemeTensor X W T) N ωT l).1 idclass
  exact recognitionCanonicalTwistVanishing s hd T
    ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X T).1 positive) iso q pos

/-- A polynomial taking just the values zero and one on all integral inputs
is constant. Use infinitely many roots of the single polynomial p(p−1). -/
private theorem polynomial_one {p : Polynomial ℚ} (zero : p.eval 0 = 1)
    (bits : ∀ n : ℤ, p.eval (n : ℚ) = 0 ∨ p.eval (n : ℚ) = 1) : p = 1 := by
  have vanish : p * (p - 1) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.infinite_of_injective_forall_mem (f := fun n : ℤ => (n : ℚ)) Int.cast_injective
    intro n
    change (p * (p-1)).eval (n : ℚ) = 0
    rcases bits n with h | h <;> simp [h]
  rcases mul_eq_zero.mp vanish with hp | hp
  · simp [hp] at zero
  · exact sub_eq_zero.mp hp

include hd amp in
/-- The integral Picard group of a smooth Fano threefold has zero numerical
kernel over its original algebraically closed characteristic-zero field. -/
theorem fano_picard_numerical_kernel (x : X.picardGroup)
    (null : ∀ C : ProperCurve s, curvePicardDegree s C x = 0) : x = 0 := by
  classical
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  obtain ⟨L,hL,rfl⟩ := Stacks.SheafOfModules.exists_picardClass_eq X.presheaf X.ringCatIsSheaf x
  letI inv : Stacks.Ample.IsInvertibleModule X L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).1 hL
  let P := tensorPowModule X L
  letI powerInv (n : ℤ) : Stacks.Ample.IsInvertibleModule X (P n) :=
    Stacks.Ample.isInvertibleModule_tensorPowModule X L n
  letI (n : ℤ) : (P n).IsCoherent := SheafOfModules.isCoherent_of_isInvertible k s (P n)
  let h (n : ℤ) := Module.finrank k (cohomologyOverField k s (P n) 0)
  have num (n : ℤ) (C : ProperCurve s) : curvePicardDegree s C (X.picardClass (P n) (powerInv n)) = 0 := by
    calc
      _ = curvePicardDegree s C (n • X.picardClass L hL) :=
        congrArg (curvePicardDegree s C) (amplePower_picardClass L n)
      _ = 0 := (map_zsmul (curvePicardDegree s C) n _).trans
        ((congrArg (fun z : ℤ => n • z) (null C)).trans (smul_zero _))
  have hv (n : ℤ) : eulerCharacteristic k s (P n) = (h n : ℤ) := by
    simpa only [h, pow_zero, one_mul] using recognitionEulerSingle s (P n) 0
      (fun q hq => higher_vanishing_for_numerically_trivial s hd amp (P n) (num n) q
        (Nat.pos_of_ne_zero hq))
  have hzero : h 0 = 1 :=
    (finrank_cohomologyOverField_eq_of_iso k s (tensorPowModuleZeroIso X L) 0).trans
      (recognitionConstantRank s)
  have bit (n : ℤ) : h n = 0 ∨ h n = 1 := by
    by_cases hh : h n = 0
    · exact Or.inl hh
    right
    have posr : 0 < Module.finrank k (globalSectionsOverField k s (P n)) := by
      rw [finrank_globalSectionsOverField]
      exact Nat.pos_of_ne_zero hh
    letI : Nontrivial (globalSectionsOverField k s (P n)) := Module.nontrivial_of_finrank_pos posr
    obtain ⟨v,hv'⟩ := exists_ne (0 : globalSectionsOverField k s (P n))
    have eq := trivial_class_of_section s hd amp (num n) (v : Γ(P n,⊤)) hv'
    obtain ⟨e⟩ := (X.picardClass_eq_zero_iff _ _).1 eq
    exact (finrank_cohomologyOverField_eq_of_iso k s e 0).trans (recognitionConstantRank s)
  obtain ⟨p,_,values,_⟩ := tensorEulerPolynomialWithDegree s 3 hd L
  have sample (j : ℤ) : p.eval (j : ℚ) = (h j : ℚ) := by
    let N := Stacks.SheafOfModules.Invertible.tensorPower X.presheaf X.ringCatSheaf.2 L j
    let e : N ≅ P j := Stacks.PowerFamilyBridge.tensorPowerModuleIso X L j
    let hN : N.IsCoherent := Stacks.AlgebraicGeometry.RelativeSerreVanishing.isCoherent_of_iso
      e.symm (inferInstanceAs (P j).IsCoherent)
    have v := (values j).trans (congrArg (fun z : ℤ => (z : ℚ))
      ((@eulerCharacteristic_eq_of_iso k _ X s _ N (P j)
        hN _ e).trans (hv j)))
    simpa only [Int.cast_natCast] using v
  have p_one := polynomial_one (p := p) (by simpa [hzero] using sample 0) (fun n => by
    rw [sample]
    rcases bit n with eq | eq <;> simp [eq])
  have rankone : h 1 = 1 := by
    have eq := sample 1
    rw [p_one] at eq
    simpa using eq.symm
  have nonzero : 0 < Module.finrank k (globalSectionsOverField k s L) := by
    have eq : Module.finrank k (globalSectionsOverField k s L) = h 1 :=
      (finrank_globalSectionsOverField k s L).trans
        (finrank_cohomologyOverField_eq_of_iso k s (tensorPowModuleOneIso X L) 0).symm
    exact lt_of_lt_of_eq (show 0 < h 1 by omega) eq.symm
  letI : Nontrivial (globalSectionsOverField k s L) := Module.nontrivial_of_finrank_pos nonzero
  obtain ⟨v,hv'⟩ := exists_ne (0 : globalSectionsOverField k s L)
  exact trivial_class_of_section s hd amp null (v : Γ(L,⊤)) hv'

end FanoThreefolds.PanelB.DegreeBound
end BoundKernelScope

section BoundGeneratorScope

open CategoryTheory AlgebraicGeometry MonoidalCategory
open Stacks.SheafOfModules (schemeTensorPower)

universe u

namespace FanoThreefolds.PanelB.DegreeBound

/-- Numerical Picard number one for a smooth Fano threefold gives an actual
integral and ample Picard generator over the same field. This proves the
reduction without imposing finite generation or a numerical lattice as input. -/
theorem rankOneFanoPrimitiveGeneratorStatement_proved :
    RankOneFanoPrimitiveGeneratorStatement.{u} := by
  intro k _ _ _ X s _ _ hd anti amp rho
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  let A := sheafDual (canonicalBundle s)
  let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 anti
  obtain ⟨C⟩ := exists_properCurve_of_dim_three s hd
  let deg := curvePicardDegree s C
  have injective : Function.Injective deg := curvePicardDegree_injective_of_numerical_kernel s
    amp rho C (fano_picard_numerical_kernel s hd amp)
  have pos : 0 < deg (X.picardClass A a) := (curvePicardDegree_class s C A).symm ▸
    properCurve_degree_pos_of_ample s A C amp
  obtain ⟨h,r,gen,hr,root⟩ := exists_oriented_generator deg injective (X.picardClass A a) pos
  obtain ⟨H,hH,rfl⟩ := Stacks.SheafOfModules.exists_picardClass_eq X.presheaf X.ringCatIsSheaf h
  letI : Stacks.Ample.IsInvertibleModule X H :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ H).1 hH
  exact ⟨H,hH,ample_of_positive_picard_root A H amp r hr root,gen,r,hr,
    (tensorPowerIso_iff_picardClass_eq_zsmul A H a hH r).2 root⟩

/-- After the explicit geometric upper degree bound, the primitive reduction
discharges all other assumptions in the exact numerical-exhaustion statement. -/
theorem rankOneExactIndexTwoAllowedDegrees_of_primitiveBound
    (bound : PrimitiveIndexTwoDegreeBoundStatement.{u}) :
    RankOneExactIndexTwoAllowedDegreesStatement.{u} := by
  intro k _ _ _ X s _ _ hd anti a amp rho index
  let A := sheafDual (canonicalBundle s)
  obtain ⟨H,h,amH,gen,r,hr,root⟩ := rankOneFanoPrimitiveGeneratorStatement_proved
    k X s hd amp rho
  letI hi : Stacks.Ample.IsInvertibleModule X H :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ H).1 h
  have frac := (tensorPowerIso_iff_picardClass_eq_zsmul A H a h r).1 root
  have rle : r ≤ 2 := index.2 ⟨hr,X.picardClass H h,frac⟩
  obtain ⟨l,hl⟩ := index.1.2
  obtain ⟨m,hm⟩ := gen.2 l
  change m • X.picardClass H h = l at hm
  have mult : r = 2*m := by
    apply gen.1
    change r • X.picardClass H h = (2*m) • X.picardClass H h
    rw [mul_zsmul, hm, ← frac]
    exact hl
  have r2 : r=2 := by omega
  obtain rfl := r2
  have square := tensor_square_of_picard_root A H a h frac
  obtain ⟨lo,up⟩ := bound k X s hd H h amH square gen
  refine ⟨H,h,hi,amH,gen,square,?_⟩
  omega

end FanoThreefolds.PanelB.DegreeBound
end BoundGeneratorScope
