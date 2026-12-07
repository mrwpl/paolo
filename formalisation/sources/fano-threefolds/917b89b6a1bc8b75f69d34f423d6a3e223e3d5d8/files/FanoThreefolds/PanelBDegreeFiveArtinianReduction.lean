import FanoThreefolds.PanelBSectionNormality
import FanoThreefolds.PanelBSectionHilbertSeries
import StacksFrontier.AlgebraicGeometry.Modules.SectionsLeftExact
import FanoThreefolds.PanelBDegreeFiveCoordinateRing
import StacksFrontier.AlgebraicGeometry.ProjTwistSectionRing.Multiplication
import StacksFrontier.AlgebraicGeometry.TwistTensor.MulSectionDegreeSection
import StacksFrontier.AlgebraicGeometry.Curves.PlaneCurveIrreducibleEquation
import FanoThreefolds.PanelBRecognitionGradedLift
import StacksFrontier.AlgebraicGeometry.Curves.PlaneCurveGenus
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Algebra.Bilinear
import FanoThreefolds.PanelBEllipticQuinticSections
import Mathlib.RingTheory.Artinian.Algebra

section
section
open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Stacks.Ample (tensorPowModule tensorPowModuleOneIso tensorPowModuleAddIso)
universe u
namespace FanoThreefolds.PanelB

attribute [local instance] recognitionDivisorInvertible
@[instance_reducible] noncomputable local instance regularParameterMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- Multiplication by the prescribed Cartier section with a chosen identification
of its tensor target. The target can in particular be the actual restricted
ambient twist, with multiplication normalized on homogeneous polynomials. -/
noncomputable def regularParameterArrow {Y : Scheme.{u}} {A L B : Y.Modules}
    (t : L.sections) (e : A ⊗ L ≅ B) : A ⟶ B :=
  ((ρ_ A).inv ≫ A ◁ L.unitHomEquiv.symm t) ≫ e.hom

/-- Exactness for genuine linear restrictions to the regular member, and
surjectivity and higher vanishing in the precise range supplied by cohomology. -/
theorem regularParameterSections {k : Type u} [Field k] {Y : Scheme.{u}}
    (s : Y ⟶ Spec (.of k)) (L A B : Y.Modules) [Stacks.Ample.IsInvertibleModule Y L]
    [Stacks.Ample.IsInvertibleModule Y A] (t : L.sections)
    (reg : IsRegularSection Y.sheaf.obj Y.ringCatSheaf.property t) (e : A ⊗ L ≅ B) :
    let i := (zeroScheme Y L (t.eval (op ⊤))).subschemeι
    let m := (globalSectionsOverFieldMap k s (regularParameterArrow t e)).hom
    let r := recognitionRestriction s B i
    Function.Injective m ∧ Function.Exact m r ∧
      (Subsingleton (cohomologyOverField k s A 1) → Function.Surjective r) ∧
      ∀ q, Subsingleton (cohomologyOverField k s B q) →
        Subsingleton (cohomologyOverField k s A (q+1)) →
        Subsingleton (cohomologyOverField k (i ≫ s) ((Scheme.Modules.pullback i).obj B) q) := by
  intro i m r
  let φ := regularParameterArrow t e
  let g := (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app B
  let M := (Scheme.Modules.pullback i).obj B
  let p := (Scheme.Modules.pushforward i).mapIso ((Scheme.Modules.pullback i).mapIso e)
  obtain ⟨w, seq⟩ := shortExact_zeroScheme_twist_of_isRegularSection Y L t reg A
  let S := ShortComplex.mk _ _ w
  have natural : e.hom ≫ g = S.g ≫ p.hom :=
    (Scheme.Modules.pullbackPushforwardAdjunction i).unit.naturality e.hom
  have fg : φ ≫ g = 0 := by
    change (S.f ≫ e.hom) ≫ g = 0
    rw [Category.assoc,natural,← Category.assoc,S.zero,Limits.zero_comp]
  have ex : (ShortComplex.mk φ g fg).ShortExact := ShortComplex.shortExact_of_iso (S₁ := S)
    (ShortComplex.isoMk (Iso.refl _) e p (by simp [φ,regularParameterArrow,S]) natural) seq
  letI : Mono φ := ex.mono_f
  have raw (z : globalSectionsOverField k s B) : r z = g.app ⊤ z := rfl
  obtain ⟨_,_,_,hδ,_⟩ := exists_cohomologyOverField_longExactSequence k s ex
  have sur (q : ℕ) (a : Subsingleton (cohomologyOverField k s A (q+1))) :
      Function.Surjective (cohomologyOverFieldMap k s g q).hom :=
    fun y => (hδ q y).1 (a.elim _ _)
  refine ⟨Stacks.AlgebraicGeometry.Modules.injective_app_of_mono φ ⊤,?_,?_,?_⟩
  · intro z
    rw [raw]
    constructor
    · exact Stacks.Algebraization.exists_app_eq_of_shortExact _ ex ⊤ z
    · rintro ⟨x,rfl⟩
      exact congrArg (fun h : A ⟶ _ => h.val.app (op ⊤) x) fg
  · intro a y
    obtain ⟨x,hx⟩ := (surjective_cohomologyOverFieldMap_zero_iff k s g).1 (sur 0 a) y
    exact ⟨x,(raw x).trans hx⟩
  · intro q b a
    apply (cohomologyOverFieldPushforwardIsoOfIsClosedImmersion k i s M q).toLinearEquiv.toEquiv.subsingleton_congr.mpr
    refine ⟨fun x y => ?_⟩
    obtain ⟨v,rfl⟩ := sur q a x
    obtain ⟨u,rfl⟩ := sur q a y
    exact congrArg (cohomologyOverFieldMap k s g q).hom (b.elim v u)

noncomputable def regularTensorPowerSucc {Y : Scheme.{u}} (H : Y.Modules)
    [Stacks.Ample.IsInvertibleModule Y H] (n : ℤ) :
    tensorPowModule Y H (n-1) ⊗ H ≅ tensorPowModule Y H n :=
  whiskerLeftIso _ (tensorPowModuleOneIso Y H).symm ≪≫ tensorPowModuleAddIso Y H (n-1) 1 ≪≫
    eqToIso (congrArg (tensorPowModule Y H) (sub_add_cancel n 1))

/-- The first hyperplane on the actual threefold is arithmetically Cohen–Macaulay
in the precise sense used for restricting forms: every twist restricts
surjectively, and the cut has zero H¹ in every twist over the original k. -/
theorem indexTwo_firstCut_allTwists {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X=3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (ample : Scheme.Modules.IsAmple X H) (sq : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
    (t : H.sections) (reg : IsRegularSection X.sheaf.obj X.ringCatSheaf.property t) (n : ℤ) :
    let i := (zeroScheme X H (t.eval (op ⊤))).subschemeι
    let L := (Scheme.Modules.pullback i).obj H
    letI := isInvertible_pullbackObj i H
    Function.Surjective (recognitionRestriction s (tensorPowModule X H n) i) ∧
      Subsingleton (cohomologyOverField k (i ≫ s) (tensorPowModule _ L n) 1) := by
  intro i L
  letI := isInvertible_pullbackObj i H
  have v := regularParameterSections s H (tensorPowModule X H (n-1)) (tensorPowModule X H n)
    t reg (regularTensorPowerSucc H n)
  refine ⟨v.2.2.1 (indexTwoIntermediateCohomology s hd H ample sq _ 1 (by decide) (by decide)),?_⟩
  have h := v.2.2.2 1 (indexTwoIntermediateCohomology s hd H ample sq _ 1 (by decide) (by decide))
    (indexTwoIntermediateCohomology s hd H ample sq _ 2 (by decide) (by decide))
  let cmp := Stacks.AlgebraicGeometry.HyperplaneTwistSequence.pullbackTensorPowModuleIntIso i H n
  exact (cohomologyOverFieldIso k (i ≫ s) cmp 1).toLinearEquiv.toEquiv.subsingleton_congr.mp h

/-- Every original twist on the first member restricts onto its regular
second member, without smoothness or reducedness assumptions on either cut. -/
theorem indexTwo_secondCut_allTwists {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X=3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (ample : Scheme.Modules.IsAmple X H) (sq : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
    (t : H.sections) (reg : IsRegularSection X.sheaf.obj X.ringCatSheaf.property t) :
    let D := zeroScheme X H (t.eval (op ⊤))
    let i := D.subschemeι
    let L := (Scheme.Modules.pullback i).obj H
    letI := isInvertible_pullbackObj i H
    ∀ (b : L.sections), IsRegularSection D.subscheme.sheaf.obj D.subscheme.ringCatSheaf.property b →
      ∀ n : ℤ, Function.Surjective (recognitionRestriction (i ≫ s) (tensorPowModule _ L n)
        (zeroScheme D.subscheme L (b.eval (op ⊤))).subschemeι) := by
  intro D i L
  letI := isInvertible_pullbackObj i H
  intro b rb n
  exact (regularParameterSections (i ≫ s) L (tensorPowModule _ L (n-1)) (tensorPowModule _ L n)
    b rb (regularTensorPowerSucc L n)).2.2.1 (indexTwo_firstCut_allTwists s hd H ample sq t reg (n-1)).2

end FanoThreefolds.PanelB
end

section
open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj
universe u
namespace FanoThreefolds.PanelB

attribute [local instance] recognitionDivisorInvertible MvPolynomial.gradedAlgebra
attribute [local instance_reducible] ProjectiveSpectrum.top
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
@[instance_reducible] noncomputable local instance polynomialParameterMonoidal (Y : Scheme.{u}) :
    MonoidalCategory Y.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal Y.sheaf.obj Y.ringCatSheaf.property

local instance polynomialParameterTwistInvertible (k : Type u) [Field k] (n : ℤ) :
    Stacks.Ample.IsInvertibleModule (AlgebraicGeometry.Proj (polyGrading k 6))
      (twistingSheaf (polyGrading k 6) n) :=
  Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf _
    (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 6) n

private noncomputable abbrev mix {Y : Scheme.{u}} (F G : Y.Modules)
    (x : Γ(F,⊤)) (y : Γ(G,⊤)) : Γ(F ⊗ G,⊤) :=
  Stacks.SheafOfModules.tensorSectionsAt Y.sheaf.obj Y.ringCatSheaf.property (op ⊤) F G x y

/-- The Cartier multiplication arrow acts on global sections by the actual
mixed pure tensor, followed by the specified multiplication isomorphism. -/
private theorem mixed_arrow {Y : Scheme.{u}} (A L B : Y.Modules) (e : A ⊗ L ≅ B)
    (t : L.sections) (x : Γ(A,⊤)) :
    (regularParameterArrow t e).app ⊤ x = e.hom.app ⊤ (mix A L x (t.eval (op ⊤))) := by
  let O := SheafOfModules.unit Y.ringCatSheaf
  let one : Γ(O,⊤) := (1 : Γ(Y,⊤))
  let q := mix A O x one
  let c := L.unitHomEquiv.symm t
  have h : (ρ_ A).hom.val.app (op ⊤) q = x :=
    Stacks.SheafOfModules.tensorSections_rightUnitorAt Y.sheaf.obj Y.ringCatSheaf.property (op ⊤) A x
  have inv : (ρ_ A).inv.val.app (op ⊤) x = q :=
    (congrArg (fun z : Γ(A,⊤) => (ρ_ A).inv.val.app (op ⊤) z) h.symm).trans
      (congrArg (fun m : A ⊗ O ⟶ A ⊗ O => m.val.app (op ⊤) q) (ρ_ A).hom_inv_id)
  have ht : c.val.app (op ⊤) one = t.eval (op ⊤) := by
    rw [show c.val.app (op ⊤) one = (1 : Γ(Y, ⊤)) •
      L.presheaf.map (homOfLE (le_top : (⊤ : Y.Opens) ≤ ⊤)).op (t.eval (op ⊤))
      from Scheme.Modules.unitHomEquiv_symm_app_apply L t ⊤ 1,one_smul]
    exact L.presheaf.map_id_apply _ _
  change e.hom.app ⊤ ((A ◁ c).val.app (op ⊤) ((ρ_ A).inv.val.app (op ⊤) x)) = _
  apply congrArg (e.hom.app ⊤)
  rw [inv]
  refine (congrArg (fun f : A ⊗ O ⟶ A ⊗ L => f.val.app (op ⊤) q)
    (MonoidalCategory.id_tensorHom A c).symm).trans ?_
  exact (Stacks.SheafOfModules.tensorSections_tensorMapAt Y.sheaf.obj Y.ringCatSheaf.property
    (op ⊤) A A O L (𝟙 A) c x one).trans (congrArg (mix A L x) ht)

noncomputable def polynomialProductIso {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6)) (n m : ℕ) :
    degreeFiveTwist j n ⊗ degreeFiveTwist j m ≅ degreeFiveTwist j (n+m : ℕ) :=
  let A := polyGrading k 6
  let T := twistingSheaf A
  (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso j (T n) (T m)).symm ≪≫
    (Scheme.Modules.pullback j).mapIso (twistTensorIsoTwist A
      (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 7) k) n m (n+m : ℕ)
      (Nat.cast_add n m).symm)

private theorem regularCuts_pull_tensor {X Y : Scheme.{u}} (j : X ⟶ Y) (L M : Y.Modules)
    (a : Γ(L, ⊤)) (b : Γ(M, ⊤)) :
    (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso j L M).hom.app ⊤
      (pullbackSectionTop j (L ⊗ M) (mix L M a b)) =
    mix ((Scheme.Modules.pullback j).obj L) ((Scheme.Modules.pullback j).obj M)
      (pullbackSectionTop j L a) (pullbackSectionTop j M b) := by
  let c := Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso j L M
  let A := (Scheme.Modules.pullback j).obj L
  let B := (Scheme.Modules.pullback j).obj M
  exact (congrArg (fun z : Γ((Scheme.Modules.pullback j).obj (L ⊗ M), ⊤) => c.hom.app ⊤ z)
      (pullbackGlobalSections_eq_pullbackSectionTop j (L ⊗ M) (mix L M a b)).symm).trans
    ((Stacks.PullbackTensorIso.pullbackGlobalSections_tensorSectionsAt j L M a b).trans
      (congrArg₂ (mix A B) (pullbackGlobalSections_eq_pullbackSectionTop j L a)
        (pullbackGlobalSections_eq_pullbackSectionTop j M b)))

private theorem regularCuts_pull_product_iso {X Y : Scheme.{u}} (j : X ⟶ Y)
    (L M N : Y.Modules) (e : L ⊗ M ≅ N) (a : Γ(L, ⊤)) (b : Γ(M, ⊤)) :
    ((Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso j L M).symm ≪≫
      (Scheme.Modules.pullback j).mapIso e).hom.app ⊤
      (mix ((Scheme.Modules.pullback j).obj L) ((Scheme.Modules.pullback j).obj M)
        (pullbackSectionTop j L a) (pullbackSectionTop j M b)) =
      pullbackSectionTop j N (e.hom.app ⊤ (mix L M a b)) := by
  let c := Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso j L M
  let v := mix L M a b
  let w := pullbackSectionTop j (L ⊗ M) v
  have inv : c.inv.app ⊤ (mix ((Scheme.Modules.pullback j).obj L) ((Scheme.Modules.pullback j).obj M)
      (pullbackSectionTop j L a) (pullbackSectionTop j M b)) = w :=
    (congrArg (fun z => c.inv.app ⊤ z) (regularCuts_pull_tensor j L M a b).symm).trans
      (Scheme.Modules.app_inv_app c ⊤ w)
  exact (congrArg (fun z => ((Scheme.Modules.pullback j).map e.hom).app ⊤ z) inv).trans
    (pullbackSectionTop_naturality j e.hom v)

set_option maxHeartbeats 600000 in
private theorem regularCuts_ambient_product (k : Type u) [Field k] (n m : ℕ)
    (a : polyGrading k 6 n) (b : polyGrading k 6 m) :
    let A := polyGrading k 6
    let P := AlgebraicGeometry.Proj A
    let T : ℤ → P.Modules := twistingSheaf A
    let e := twistTensorIsoTwist A (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 7) k)
      n m (n+m : ℕ) (Nat.cast_add n m).symm
    e.hom.app ⊤ (mix (Y := P) (T n) (T m) (degreeSection A n a) (degreeSection A m b)) =
      degreeSection A (n+m) ⟨a.val*b.val,SetLike.mul_mem_graded a.property b.property⟩ := by
  intro A P T e
  let ab : A (n + m) := ⟨a.val*b.val,SetLike.mul_mem_graded a.property b.property⟩
  let w := Stacks.AlgebraicGeometry.TwistTensor.mulSection A (n : ℤ) (m : ℤ)
    (op (⊤ : P.Opens)) (degreeSection A n a) (degreeSection A m b)
  let τ := eqToHom (congrArg (Stacks.AlgebraicGeometry.TwistTensor.twist A) (Nat.cast_add n m).symm)
  have key : e.hom.app ⊤ (mix (Y := P) (T n) (T m) (degreeSection A n a) (degreeSection A m b))
      = τ.val.app (op (⊤ : P.Opens)) w := rfl
  exact key.trans (Stacks.AlgebraicGeometry.TwistTensor.mulSection_degreeSection A n m a b ab rfl)

set_option maxHeartbeats 600000 in
/-- Equation 01MO for the restricted *polynomial* sections in their actual
ambient twists. The multiplication is the same as in the Cartier sequence. -/
theorem degreeFive_pulled_product {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6)) (n m : ℕ)
    (a : polyGrading k 6 n) (b : polyGrading k 6 m) :
    (polynomialProductIso j n m).hom.app ⊤ (mix _ _ (degreeFiveFormRestriction j n a)
      (degreeFiveFormRestriction j m b)) =
      degreeFiveFormRestriction j (n+m) ⟨a.val*b.val,SetLike.mul_mem_graded a.property b.property⟩ := by
  let A := polyGrading k 6
  let P := AlgebraicGeometry.Proj A
  let T : ℤ → P.Modules := twistingSheaf A
  let e := twistTensorIsoTwist A (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 7) k)
    n m (n+m : ℕ) (Nat.cast_add n m).symm
  let x := degreeSection A n a
  let y := degreeSection A m b
  rw [degreeFiveFormRestriction_apply j n a, degreeFiveFormRestriction_apply j m b,
      degreeFiveFormRestriction_apply j (n+m) _]
  exact (regularCuts_pull_product_iso j (T n) (T m) (T (n+m : ℕ)) e x y).trans
    (congrArg (pullbackSectionTop j (T (n+m : ℕ))) (regularCuts_ambient_product k n m a b))

/-- The supplied linear polynomial acts on the original section spaces by
the Cartier arrow, with a literal homogeneous polynomial product upstairs. -/
theorem degreeFive_linear_action_on_forms {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6)) (n : ℕ) (l : polyGrading k 6 1)
    (a : polyGrading k 6 n) :
    let t := Stacks.SheafOfModules.sectionsOfTop _ (degreeFiveFormRestriction j 1 l)
    let e := polynomialProductIso j n 1
    (regularParameterArrow t e).app ⊤ (degreeFiveFormRestriction j n a) =
      degreeFiveFormRestriction j (n+1) ⟨a.val*l.val,SetLike.mul_mem_graded a.property l.property⟩ := by
  intro t e
  let L := degreeFiveTwist j 1
  let B := degreeFiveTwist j n
  let G := degreeFiveTwist j (n+1 : ℕ)
  exact ((mixed_arrow B L G e t _).trans
    (congrArg (fun z => e.hom.app ⊤ (mix B L (degreeFiveFormRestriction j n a) z))
      (Stacks.SheafOfModules.sectionsOfTop_eval_top L (degreeFiveFormRestriction j 1 l)))).trans
    (degreeFive_pulled_product j n 1 a l)

/-- Division by a regular linear form along an actual embedded Cartier cut:
every degree-(n+1) equation vanishing on the cut is a linear-form multiple
modulo the preceding image ideal. The coefficient is an actual degree-n
homogeneous polynomial whenever degree-n restriction on the preceding image
is onto. The criterion also detects all multiples, including zero. -/
theorem degreeFive_equation_on_regular_cut_iff {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6)) [IsClosedImmersion j]
    (l : polyGrading k 6 1) (n : ℕ)
    (onto : Function.Surjective (degreeFiveFormRestriction j n)) :
    let L := degreeFiveTwist j 1
    letI : Stacks.Ample.IsInvertibleModule X L := isInvertible_pullbackObj j
      (twistingSheaf (polyGrading k 6) 1)
    let t := Stacks.SheafOfModules.sectionsOfTop L (degreeFiveFormRestriction j 1 l)
    ∀ (reg : IsRegularSection X.sheaf.obj X.ringCatSheaf.property t),
      let i := (zeroScheme X L (t.eval (op ⊤))).subschemeι
      ∀ q : polyGrading k 6 (n+1), q.val ∈ idealOfClosedSubscheme (polyGrading k 6) (i ≫ j) ↔
        ∃ a : polyGrading k 6 n,
          q.val - a.val*l.val ∈ idealOfClosedSubscheme (polyGrading k 6) j := by
  let A := polyGrading k 6
  let T := twistingSheaf A
  let p := projToSpecCoeff k 6
  intro L
  letI : Stacks.Ample.IsInvertibleModule X L := isInvertible_pullbackObj j (T 1)
  intro t reg i q
  let B := degreeFiveTwist j n
  let G := degreeFiveTwist j ((n+1 : ℕ) : ℤ)
  letI : Stacks.Ample.IsInvertibleModule X B := isInvertible_pullbackObj j (T n)
  let e := polynomialProductIso j n 1
  let m := (globalSectionsOverFieldMap k (j ≫ p) (regularParameterArrow t e)).hom
  let r := recognitionRestriction (j ≫ p) G i
  let R := degreeFiveFormRestriction j (n+1)
  have ex : Function.Exact m r := (regularParameterSections (j ≫ p) L B G t reg e).2.1
  have value (a : A n) : m (degreeFiveFormRestriction j n a) =
      R ⟨a.val*l.val,SetLike.mul_mem_graded a.property l.property⟩ :=
    degreeFive_linear_action_on_forms j n l a
  have quotient : q.val ∈ idealOfClosedSubscheme A (i ≫ j) ↔ r (R q)=0 := by
    refine (formRestriction_zero_iff_mem_ideal (i ≫ j) (n+1) q).symm.trans ?_
    let c := (Scheme.Modules.pullbackComp i j).app (T (n+1 : ℕ))
    have h := pullbackSectionTop_comp i j (T (n+1 : ℕ)) (degreeSection A _ q)
    change c.inv.app ⊤ (degreeFiveFormRestriction (i ≫ j) _ q) = r (R q) at h
    rw [←h]
    exact ⟨fun z => (congrArg (c.inv.app ⊤) z).trans (map_zero _),
      fun z => Scheme.Modules.inv_app_injective c (op ⊤) (z.trans (map_zero _).symm)⟩
  rw [quotient,ex (R q)]
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨a,rfl⟩ := onto v
    let al : A (n+1) := ⟨a.val*l.val,SetLike.mul_mem_graded a.property l.property⟩
    refine ⟨a,(formRestriction_zero_iff_mem_ideal j (n+1) (q-al)).1 ?_⟩
    exact (R.map_sub q al).trans (sub_eq_zero.mpr (hv.symm.trans (value a)))
  · rintro ⟨a,ha⟩
    let al : A (n+1) := ⟨a.val*l.val,SetLike.mul_mem_graded a.property l.property⟩
    have h := (formRestriction_zero_iff_mem_ideal j (n+1) (q-al)).2 ha
    refine ⟨degreeFiveFormRestriction j n a,(value a).trans ?_⟩
    exact (sub_eq_zero.mp ((R.map_sub q al).symm.trans h)).symm

end FanoThreefolds.PanelB
end

section
open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj

universe u
namespace FanoThreefolds.PanelB
attribute [local instance] recognitionDivisorInvertible MvPolynomial.gradedAlgebra
@[instance_reducible] noncomputable local instance intrinsicPolynomialRegularMonoidal (Y : Scheme.{u}) :
    MonoidalCategory Y.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal Y.sheaf.obj Y.ringCatSheaf.property
local instance polynomialRegularTwistInvertible (k : Type u) [Field k] (n : ℤ) :
    Stacks.Ample.IsInvertibleModule (AlgebraicGeometry.Proj (polyGrading k 6))
      (twistingSheaf (polyGrading k 6) n) :=
  Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf _
    (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 6) n

private theorem equation_on_composite {k : Type u} [Field k] {X Y : Scheme.{u}}
    (i : Y ⟶ X) [IsClosedImmersion i]
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6)) [IsClosedImmersion j]
    (n : ℕ) (q : polyGrading k 6 n) :
    q.val ∈ idealOfClosedSubscheme (polyGrading k 6) (i ≫ j) ↔
      recognitionRestriction (j ≫ projToSpecCoeff k 6) (degreeFiveTwist j n) i
        (degreeFiveFormRestriction j n q) = 0 := by
  refine (formRestriction_zero_iff_mem_ideal (i ≫ j) n q).symm.trans ?_
  let T := twistingSheaf (polyGrading k 6) (n : ℤ)
  let e := (Scheme.Modules.pullbackComp i j).app T
  let r := recognitionRestriction (j ≫ projToSpecCoeff k 6) (degreeFiveTwist j n) i
  have h := pullbackSectionTop_comp i j T (degreeSection (polyGrading k 6) n q)
  change e.inv.app ⊤ (degreeFiveFormRestriction (i ≫ j) n q) = r (degreeFiveFormRestriction j n q) at h
  constructor
  · intro hz
    exact h.symm.trans ((congrArg (e.inv.app ⊤) hz).trans (map_zero _))
  · intro hz
    exact Scheme.Modules.inv_app_injective e (op ⊤) (h.trans (hz.trans (map_zero _).symm))

/-- A regular hyperplane section acts by a genuine nonzerodivisor on the
ungraded homogeneous coordinate ring of the *supplied* embedded scheme.
No normal generation, reducedness, or nonempty zero scheme is required. -/
theorem degreeFive_linear_form_regular_on_coordinate_ring {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6)) [IsClosedImmersion j]
    (l : polyGrading k 6 1) :
    let L := degreeFiveTwist j 1
    letI : Stacks.Ample.IsInvertibleModule X L := isInvertible_pullbackObj j (twistingSheaf (polyGrading k 6) 1)
    let t := Stacks.SheafOfModules.sectionsOfTop L (degreeFiveFormRestriction j 1 l)
    IsRegularSection X.sheaf.obj X.ringCatSheaf.property t →
      IsRegular (Ideal.Quotient.mk (idealOfClosedSubscheme (polyGrading k 6) j) l.val) := by
  let A := polyGrading k 6
  let I := idealOfClosedSubscheme A j
  let T := twistingSheaf A
  let p := projToSpecCoeff k 6
  intro L
  letI : Stacks.Ample.IsInvertibleModule X L := isInvertible_pullbackObj j (T 1)
  intro t reg
  have homogeneous (n : ℕ) (a : A n) (inI : a.val*l.val ∈ I) : a.val ∈ I := by
    let B := degreeFiveTwist j n
    let G := degreeFiveTwist j (n+1 : ℕ)
    letI : Stacks.Ample.IsInvertibleModule X B := isInvertible_pullbackObj j (T n)
    let e := polynomialProductIso j n 1
    let m := (globalSectionsOverFieldMap k (j ≫ p) (regularParameterArrow t e)).hom
    have inj : Function.Injective m := (regularParameterSections (j ≫ p) L B G t reg e).1
    have hz := (formRestriction_zero_iff_mem_ideal j (n+1)
      ⟨a.val*l.val,SetLike.mul_mem_graded a.property l.property⟩).2 inI
    exact (formRestriction_zero_iff_mem_ideal j n a).1
      (inj ((degreeFive_linear_action_on_forms j n l a).trans (hz.trans m.map_zero.symm)))
  have cancel (f : MvPolynomial (Fin 7) k) (h : f*l.val ∈ I) : f ∈ I := by
    have homogeneousI := idealOfClosedSubscheme_isHomogeneous A j
    apply (homogeneousI.mem_iff A).2
    intro n
    apply homogeneous n (DirectSum.decompose A f n)
    exact DirectSum.coe_decompose_mul_add_of_right_mem A (i := n) l.property ▸
      (homogeneousI.mem_iff A).1 h (n+1)
  let mk := Ideal.Quotient.mk I
  have right : IsRightRegular (mk l.val) := by
    intro a b equal
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective (I := I) a
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective (I := I) b
    apply Ideal.Quotient.eq.mpr
    apply cancel
    rw [sub_mul]
    exact Ideal.Quotient.eq.mp ((mk.map_mul a l.val).trans (equal.trans (mk.map_mul b l.val).symm))
  exact ⟨fun a b e => right ((mul_comm a (mk l.val)).trans (e.trans (mul_comm (mk l.val) b))),right⟩

/-- Cutting out a nonempty regular hyperplane member adds exactly its linear
equation to the actual saturated homogeneous ideal, provided the preceding
image is normally generated. This covers the third cut on the genus-one
curve even when restriction to the resulting finite scheme is incomplete
in degree one. -/
theorem degreeFive_ideal_regular_hyperplane {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6)) [IsClosedImmersion j]
    (l : polyGrading k 6 1) (onto : ∀ n, Function.Surjective (degreeFiveFormRestriction j n)) :
    let L := degreeFiveTwist j 1
    letI : Stacks.Ample.IsInvertibleModule X L := isInvertible_pullbackObj j (twistingSheaf (polyGrading k 6) 1)
    let t := Stacks.SheafOfModules.sectionsOfTop L (degreeFiveFormRestriction j 1 l)
    ∀ (reg : IsRegularSection X.sheaf.obj X.ringCatSheaf.property t),
      let D := zeroScheme X L (t.eval (op ⊤))
      Nonempty D.subscheme →
        idealOfClosedSubscheme (polyGrading k 6) (D.subschemeι ≫ j) =
          idealOfClosedSubscheme (polyGrading k 6) j ⊔ Ideal.span {l.val} := by
  let A := polyGrading k 6
  let T := twistingSheaf A
  let I := idealOfClosedSubscheme A j
  intro L
  letI : Stacks.Ample.IsInvertibleModule X L := isInvertible_pullbackObj j (T 1)
  intro t reg D nonemptyD
  letI : Nonempty D.subscheme := nonemptyD
  let i := D.subschemeι
  let J := idealOfClosedSubscheme A (i ≫ j)
  let K := Ideal.span {l.val}
  have proper : J ≠ ⊤ := projectiveSpace_idealOfClosedSubscheme_ne_top k 7 (i ≫ j)
  have old : I ≤ J := by
    apply Ideal.span_le.mpr
    rintro _ ⟨n,q,rfl,hq⟩
    apply (equation_on_composite i j n q).2
    have eq : degreeFiveFormRestriction j n q = 0 :=
      (formRestriction_zero_iff_mem_ideal j n q).2 (mem_idealOfClosedSubscheme A j n q hq)
    rw [eq,map_zero]
  have linear : l.val ∈ J := by
    apply (equation_on_composite i j 1 l).2
    let sec := degreeFiveFormRestriction j 1 l
    have h : t.eval (op ⊤) = sec := Stacks.SheafOfModules.sectionsOfTop_eval_top L sec
    change pullbackSectionTop i L sec = 0
    have vanishes : pullbackGlobalSections i L (t.eval (op ⊤)) = 0 :=
      pullbackGlobalSections_subschemeι_zeroScheme_eq_zero X L (t.eval (op ⊤))
    exact (congrArg (pullbackSectionTop i L) h.symm).trans
      ((pullbackGlobalSections_eq_pullbackSectionTop i L (t.eval (op ⊤))).symm.trans vanishes)
  refine le_antisymm ?_ (sup_le old (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr linear)))
  apply Ideal.span_le.mpr
  rintro _ ⟨n,q,rfl,hq⟩
  have hJ : q.val ∈ J := mem_idealOfClosedSubscheme A (i ≫ j) n q hq
  cases n with
  | zero =>
    have homogeneous : q.val.IsHomogeneous 0 := q.property
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
      (Nat.eq_zero_of_le_zero homogeneous.totalDegree_le)
    have hz : q.val.coeff 0 = 0 := by
      by_contra hn
      apply proper
      apply J.eq_top_of_isUnit_mem hJ
      rw [hC]
      exact (isUnit_iff_ne_zero.mpr hn).map MvPolynomial.C
    rw [hC,hz,map_zero]
    exact zero_mem _
  | succ n =>
    obtain ⟨a,ha⟩ := (degreeFive_equation_on_regular_cut_iff j l n (onto n) reg q).1 hJ
    have b : a.val*l.val ∈ K := K.mul_mem_left _ (Ideal.subset_span (Set.mem_singleton _))
    have diff : q.val-a.val*l.val ∈ I ⊔ K := (le_sup_left : I ≤ I ⊔ K) ha
    have prod : a.val*l.val ∈ I ⊔ K := (le_sup_right : K ≤ I ⊔ K) b
    change q.val ∈ I ⊔ K
    simpa only [sub_add_cancel] using (I ⊔ K).add_mem diff prod

end FanoThreefolds.PanelB
end

section
open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj
universe u
namespace FanoThreefolds.PanelB
attribute [local instance] recognitionDivisorInvertible MvPolynomial.gradedAlgebra
@[instance_reducible] noncomputable local instance intrinsicEmbeddedLadderMonoidal (Y : Scheme.{u}) :
    MonoidalCategory Y.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal Y.sheaf.obj Y.ringCatSheaf.property

local instance intrinsicLadderTwistInvertible {k : Type u} [Field k] (n : ℤ) :
    Stacks.Ample.IsInvertibleModule (AlgebraicGeometry.Proj (polyGrading k 6))
      (twistingSheaf (polyGrading k 6) n) :=
  Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf _
    (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 6) n

local instance intrinsicLadderPullTwistInvertible {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6)) (n : ℤ) :
    Stacks.Ample.IsInvertibleModule X (degreeFiveTwist j n) :=
  isInvertible_pullbackObj j (twistingSheaf (polyGrading k 6) n)

private noncomputable def restrictSuccessorIso {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6)) {H : X.Modules}
    (e : degreeFiveTwist j 1 ≅ H) (n : ℤ) :
    degreeFiveTwist j (n-1) ⊗ H ≅ degreeFiveTwist j n :=
  let T := twistingSheaf (polyGrading k 6)
  whiskerLeftIso _ e.symm ≪≫
    (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso j (T (n-1)) (T 1)).symm ≪≫
    (Scheme.Modules.pullback j).mapIso (twistTensorIsoTwist _
      (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 7) k) (n-1) 1 n (sub_add_cancel n 1))

/-- An arbitrary chosen Cartier member of the given polarization can be
represented by an actual ambient linear polynomial; its ideal, projection
and regularity refer to the original chosen divisor. -/
theorem represent_embedded_regular_member {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6)) [IsClosedImmersion j]
    (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H] (e : degreeFiveTwist j 1 ≅ H)
    (complete : ∀ n, Function.Surjective (degreeFiveFormRestriction j n))
    (t : H.sections) (reg : IsRegularSection X.sheaf.obj X.ringCatSheaf.property t) :
    let A := polyGrading k 6
    let I := idealOfClosedSubscheme A j
    let D := zeroScheme X H (t.eval (op ⊤))
    ∃ l : A 1, e.hom.app ⊤ (degreeFiveFormRestriction j 1 l) = t.eval (op ⊤) ∧
      IsRegular (Ideal.Quotient.mk I l.val) ∧
      (Nonempty D.subscheme → idealOfClosedSubscheme A (D.subschemeι ≫ j) = I ⊔ Ideal.span {l.val}) := by
  intro A I D
  obtain ⟨l,hl⟩ := complete 1 (e.inv.app ⊤ (t.eval (op ⊤)))
  let L := degreeFiveTwist j 1
  let t' := Stacks.SheafOfModules.sectionsOfTop L (degreeFiveFormRestriction j 1 l)
  have pin := (congrArg (e.hom.app ⊤) hl).trans (Scheme.Modules.app_inv_app e.symm ⊤ _)
  have eqD : zeroScheme X L (t'.eval (op ⊤)) = D :=
    zeroScheme_eq_of_iso e ((congrArg (e.hom.app ⊤)
      (Stacks.SheafOfModules.sectionsOfTop_eval_top L _)).trans pin)
  have effectiveD : Stacks.Divisors.IsEffectiveCartierDivisor D :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X H t).2 reg
  have effective' : Stacks.Divisors.IsEffectiveCartierDivisor (zeroScheme X L (t'.eval (op ⊤))) :=
    (congrArg Stacks.Divisors.IsEffectiveCartierDivisor eqD).mpr effectiveD
  have good : IsRegularSection X.sheaf.obj X.ringCatSheaf.property t' :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X L t').1 effective'
  refine ⟨l,pin,degreeFive_linear_form_regular_on_coordinate_ring j l good,fun nonemptyD => ?_⟩
  have result := degreeFive_ideal_regular_hyperplane j l complete good
    (by rw [eqD]; exact nonemptyD)
  exact (congrArg (fun D : X.IdealSheafData => idealOfClosedSubscheme A (D.subschemeι ≫ j)) eqD).symm.trans result

/-- Every homogeneous polynomial restriction remains onto after cutting
by any regular member of a complete system with vanishing intermediate
cohomology. The twists on the new scheme are the actual pulled plane twists. -/
theorem embedded_cut_forms_onto {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6)) [IsClosedImmersion j]
    (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H] (e : degreeFiveTwist j 1 ≅ H)
    (complete : ∀ n, Function.Surjective (degreeFiveFormRestriction j n))
    (h1 : ∀ n : ℤ, Subsingleton (cohomologyOverField k (j ≫ projToSpecCoeff k 6) (degreeFiveTwist j n) 1))
    (t : H.sections) (reg : IsRegularSection X.sheaf.obj X.ringCatSheaf.property t) :
    let i := (zeroScheme X H (t.eval (op ⊤))).subschemeι
    ∀ n, Function.Surjective (degreeFiveFormRestriction (i ≫ j) n) := by
  intro i n
  let p := projToSpecCoeff k 6
  let T := twistingSheaf (polyGrading k 6) (n : ℤ)
  let B := degreeFiveTwist j ((n : ℤ)-1)
  let G := degreeFiveTwist j n
  let r := recognitionRestriction (j ≫ p) G i
  have sur : Function.Surjective r := (regularParameterSections (j ≫ p) H B G t reg
    (restrictSuccessorIso j e n)).2.2.1 (h1 _)
  let c := (Scheme.Modules.pullbackComp i j).app T
  intro y
  obtain ⟨a,ha⟩ := sur (c.inv.app ⊤ y)
  obtain ⟨b,rfl⟩ := complete n a
  refine ⟨b,Scheme.Modules.inv_app_injective c (op ⊤) ?_⟩
  exact (pullbackSectionTop_comp i j T (degreeSection (polyGrading k 6) n b)).trans ha

/-- H¹ of every twist on the first cut vanishes as soon as H¹ and H² of
every twist vanish on its predecessor. The cohomology is taken over k. -/
theorem embedded_cut_middle_vanishing {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6))
    (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H] (e : degreeFiveTwist j 1 ≅ H)
    (hv : ∀ n : ℤ, ∀ q : ℕ, 0<q → q<3 →
      Subsingleton (cohomologyOverField k (j ≫ projToSpecCoeff k 6) (degreeFiveTwist j n) q))
    (t : H.sections) (reg : IsRegularSection X.sheaf.obj X.ringCatSheaf.property t) :
    let i := (zeroScheme X H (t.eval (op ⊤))).subschemeι
    ∀ n : ℤ, Subsingleton (cohomologyOverField k ((i ≫ j) ≫ projToSpecCoeff k 6)
      (degreeFiveTwist (i ≫ j) n) 1) := by
  intro i n
  let p := projToSpecCoeff k 6
  let T := twistingSheaf (polyGrading k 6) n
  have h := (regularParameterSections (j ≫ p) H (degreeFiveTwist j (n-1)) (degreeFiveTwist j n)
    t reg (restrictSuccessorIso j e n)).2.2.2 1 (hv n 1 (by decide) (by decide))
      (hv (n-1) 2 (by decide) (by decide))
  rw [Category.assoc]
  exact (cohomologyOverFieldIso k (i ≫ j ≫ p) ((Scheme.Modules.pullbackComp i j).app T) 1
    ).toLinearEquiv.toEquiv.subsingleton_congr.mp h

/-- An ordered complete-system linear polynomial representing a section
on the preceding scheme represents its actual restricted section below.
This is needed for the fourth parameter where finite-scheme linear
restriction is deliberately incomplete. -/
theorem represented_section_on_cut {k : Type u} [Field k] {X Z : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6)) (i : Z ⟶ X)
    (H : X.Modules) (e : degreeFiveTwist j 1 ≅ H) (l : polyGrading k 6 1)
    (b : Γ(H,⊤)) (pin : e.hom.app ⊤ (degreeFiveFormRestriction j 1 l)=b) :
    let T := twistingSheaf (polyGrading k 6) 1
    let c : degreeFiveTwist (i ≫ j) 1 ≅ (Scheme.Modules.pullback i).obj H :=
      (Scheme.Modules.pullbackComp i j).symm.app T ≪≫ (Scheme.Modules.pullback i).mapIso e
    c.hom.app ⊤ (degreeFiveFormRestriction (i ≫ j) 1 l) = pullbackSectionTop i H b := by
  intro T c
  exact (congrArg (((Scheme.Modules.pullback i).map e.hom).app ⊤)
    (pullbackSectionTop_comp i j T (degreeSection (polyGrading k 6) 1 l))).trans
    ((pullbackSectionTop_naturality i e.hom (degreeFiveFormRestriction j 1 l)).trans
      (congrArg (pullbackSectionTop i H) pin))

/-- The fourth parameter, supplied by a previous section whose restriction
is a frame, is regular on the embedded finite scheme's actual coordinate
ring even though its complete linear system on the finite scheme is larger. -/
theorem frame_form_is_regular_on_coordinate_ring {k : Type u} [Field k] {Z : Scheme.{u}}
    (j : Z ⟶ AlgebraicGeometry.Proj (polyGrading k 6)) [IsClosedImmersion j]
    (M : Z.Modules) [Stacks.Ample.IsInvertibleModule Z M] (e : degreeFiveTwist j 1 ≅ M)
    (b : Γ(M,⊤)) (frame : Stacks.ProjectiveFromSections.nvOpen M b=⊤)
    (l : polyGrading k 6 1) (pin : e.hom.app ⊤ (degreeFiveFormRestriction j 1 l)=b) :
    IsRegular (Ideal.Quotient.mk (idealOfClosedSubscheme (polyGrading k 6) j) l.val) := by
  let t := Stacks.SheafOfModules.sectionsOfTop M b
  let L := degreeFiveTwist j 1
  let v := Stacks.SheafOfModules.sectionsOfTop L (degreeFiveFormRestriction j 1 l)
  letI : IsProper (projToSpecCoeff k 6) := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 6
  letI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian (j ≫ projToSpecCoeff k 6)
  have eq := zeroScheme_eq_of_iso e ((congrArg (e.hom.app ⊤)
    (Stacks.SheafOfModules.sectionsOfTop_eval_top L _)).trans
    (pin.trans (Stacks.SheafOfModules.sectionsOfTop_eval_top M b).symm))
  have good : IsRegularSection Z.sheaf.obj Z.ringCatSheaf.property t := by
    apply (Stacks.Divisors.isRegularSection_iff_forall_associatedPoint_notMem_maximalSmul M t).2
    intro x _
    have nonzero : x ∈ Stacks.ProjectiveFromSections.nvOpen M b := by rw [frame]; trivial
    have h := (Stacks.NonvanishingSpelling.mem_nonvanishingOpen_iff Z M b x).1 nonzero
    exact fun nz => h ((congrArg (fun w : Γ(M,⊤) => M.presheaf.Γgerm x w)
      (Stacks.SheafOfModules.sectionsOfTop_eval_top M b)) ▸ nz)
  exact degreeFive_linear_form_regular_on_coordinate_ring j l
    ((isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection Z L v).1
      (by rw [eq]; exact (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection Z M t).2 good))

end FanoThreefolds.PanelB
end
end

section
section
open Module CategoryTheory MvPolynomial
universe u
namespace FanoThreefolds.PanelB

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type u} [Field k]
local notation "S" => MvPolynomial (Fin 7) k
local notation "A" => homogeneousSubmodule (Fin 7) k

/-- Homogeneous coordinate piece of an actual ordinary ideal quotient. -/
noncomputable abbrev polynomialQuotientPiece (I : Ideal S) (n : ℕ) :=
  LinearMap.range ((Ideal.Quotient.mkₐ k I).toLinearMap.comp (A n).subtype)

noncomputable abbrev quotientForm (I : Ideal S) (n : ℕ) : A n →ₗ[k] polynomialQuotientPiece I n :=
  ((Ideal.Quotient.mkₐ k I).toLinearMap.comp (A n).subtype).rangeRestrict

theorem quotientForm_onto (I : Ideal S) (n : ℕ) : Function.Surjective (quotientForm I n) :=
  LinearMap.surjective_rangeRestrict _

instance polynomialQuotientPieceFinite (I : Ideal S) (n : ℕ) :
    FiniteDimensional k (polynomialQuotientPiece I n) := by
  letI : FiniteDimensional k (A n) := Module.finite_of_finrank_pos (R := k) (by
    rw [MvPolynomial.finrank_homogeneousSubmodule,Fintype.card_fin]
    exact Nat.choose_pos (by omega))
  exact Module.Finite.of_surjective (quotientForm I n) (quotientForm_onto I n)

noncomputable def quotientPieceReduce {I J : Ideal S} (h : I ≤ J) (n : ℕ) :
    polynomialQuotientPiece I n →ₗ[k] polynomialQuotientPiece J n :=
  (((Ideal.Quotient.factorₐ k h).toLinearMap).comp (polynomialQuotientPiece I n).subtype).codRestrict _
    fun v => by
      obtain ⟨q,rfl⟩ := quotientForm_onto I n v
      exact ⟨q,rfl⟩

noncomputable def quotientPieceShift (I : Ideal S) (l : A 1) (n : ℕ) :
    polynomialQuotientPiece I n →ₗ[k] polynomialQuotientPiece I (n+1) :=
  (((LinearMap.mul k (S ⧸ I) (Ideal.Quotient.mk I l.val)).comp
    (polynomialQuotientPiece I n).subtype)).codRestrict _ fun v => by
      obtain ⟨q,rfl⟩ := quotientForm_onto I n v
      refine ⟨⟨q.val*l.val,SetLike.mul_mem_graded q.property l.property⟩,?_⟩
      exact ((Ideal.Quotient.mk I).map_mul q.val l.val).trans (mul_comm _ _)

/-- Reduction of every graded piece by one homogeneous regular linear
parameter, with the literal polynomial quotient, multiplication and reduction
maps. This includes degree zero. -/
noncomputable def polynomialLinearReduction (I : Ideal S) (homI : I.IsHomogeneous A) (l : A 1)
    (regular : IsRegular (Ideal.Quotient.mk I l.val)) : GradedLinearReduction.{u,u} k := by
  let J := I ⊔ Ideal.span {l.val}
  let reduce (n : ℕ) := quotientPieceReduce (show I ≤ J from le_sup_left) n
  let shift := quotientPieceShift I l
  let mk := Ideal.Quotient.mk I
  let π := Ideal.Quotient.mk J
  have split (n : ℕ) (q : A n) (hq : q.val ∈ J) :
      ∃ (a b : S), a ∈ I ∧ GradedRing.proj A n a + GradedRing.proj A n (b*l.val) = q.val := by
    obtain ⟨a,ha,z,hz,eq⟩ := Submodule.mem_sup.mp hq
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hz
    refine ⟨a,b,ha,?_⟩
    rw [mul_comm b l.val,← map_add,eq,GradedRing.proj_apply,DirectSum.decompose_of_mem_same A q.property]
  have onto (n : ℕ) : Function.Surjective (reduce n) := by
    intro y
    obtain ⟨q,rfl⟩ := quotientForm_onto J n y
    exact ⟨quotientForm I n q,rfl⟩
  have zero : ∀ z, reduce 0 z=0 → z=0 := by
    intro z hz
    obtain ⟨q,rfl⟩ := quotientForm_onto I 0 z
    have member : q.val ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val hz)
    obtain ⟨a,b,ha,eq⟩ := split 0 q member
    have van : GradedRing.proj A 0 (b*l.val)=0 :=
      DirectSum.coe_decompose_mul_of_right_mem_of_not_le A l.property (by decide)
    apply Subtype.ext
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change q.val ∈ I
    rw [←eq,van,add_zero]
    exact (homI.mem_iff A).1 ha 0
  refine { up := fun n => ModuleCat.of k (polynomialQuotientPiece I n)
           down := fun n => ModuleCat.of k (polynomialQuotientPiece J n)
           shift := fun n => ModuleCat.ofHom (shift n)
           reduce := fun n => ModuleCat.ofHom (reduce n)
           onto := onto
           zero_injective := (injective_iff_map_eq_zero _).2 zero
           exact := ?_
           regular := ?_ }
  · intro n z
    obtain ⟨q,rfl⟩ := quotientForm_onto I (n+1) z
    constructor
    · intro hz
      have member : q.val ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val hz)
      obtain ⟨a,b,ha,eq⟩ := split (n+1) q member
      let c := DirectSum.decompose A b n
      have decomp : GradedRing.proj A (n+1) (b*l.val) = c.val*l.val :=
        DirectSum.coe_decompose_mul_add_of_right_mem A l.property
      rw [decomp] at eq
      refine ⟨quotientForm I n c,Subtype.ext ?_⟩
      change mk l.val * mk c.val = mk q.val
      rw [←eq,map_add,show mk (GradedRing.proj A (n+1) a)=0 from
        Ideal.Quotient.eq_zero_iff_mem.mpr ((homI.mem_iff A).1 ha (n+1)),zero_add,map_mul,mul_comm]
    · rintro ⟨y,hy⟩
      obtain ⟨v,rfl⟩ := quotientForm_onto I n y
      rw [←hy]
      apply Subtype.ext
      change π l.val * π v.val = 0
      rw [show π l.val=0 from Ideal.Quotient.eq_zero_iff_mem.mpr
        ((le_sup_right : Ideal.span {l.val} ≤ J) (Ideal.subset_span (Set.mem_singleton _))),zero_mul]
  · intro n a b hab
    exact Subtype.ext (regular.left (congrArg Subtype.val hab))

/-- Multiplication by a regular linear form takes the first finite
difference of the Hilbert function, including its constant term. -/
theorem quotientPiece_hilbert_reduction (I : Ideal S) (homI : I.IsHomogeneous A) (l : A 1)
    (reg : IsRegular (Ideal.Quotient.mk I l.val)) :
    let J := I ⊔ Ideal.span {l.val}
    Module.finrank k (polynomialQuotientPiece J 0)=Module.finrank k (polynomialQuotientPiece I 0) ∧
      ∀ n, Module.finrank k (polynomialQuotientPiece J (n+1)) + Module.finrank k (polynomialQuotientPiece I n) =
        Module.finrank k (polynomialQuotientPiece I (n+1)) := by
  intro J
  let r := polynomialLinearReduction I homI l reg
  constructor
  · exact (LinearEquiv.ofBijective (r.reduce 0).hom ⟨r.zero_injective,r.onto 0⟩).finrank_eq.symm
  · intro n
    let f := r.shift n
    let g := r.reduce (n+1)
    letI : FiniteDimensional k (r.up (n+1)) := polynomialQuotientPieceFinite I (n+1)
    have rank := g.hom.finrank_range_add_finrank_ker
    have hg : LinearMap.range g.hom = ⊤ := LinearMap.range_eq_top.mpr (r.onto _)
    have hker : LinearMap.ker g.hom = LinearMap.range f.hom := (r.exact n).linearMap_ker_eq
    rw [hg,finrank_top,hker,LinearMap.finrank_range_of_inj (r.regular n)] at rank
    exact rank

end FanoThreefolds.PanelB
end

section
open MvPolynomial Module
universe u
namespace FanoThreefolds.PanelB
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type u} [Field k]
local notation "S" => MvPolynomial (Fin 7) k
local notation "A" => homogeneousSubmodule (Fin 7) k

def degreeFiveArtinRank (n : ℕ) : ℕ :=
  match n with | 0 => 1 | 1 => 3 | 2 => 1 | _ => 0

private def RankDifference (h g : ℕ → ℕ) : Prop :=
  g 0 = h 0 ∧ ∀ n, g (n+1)+h n = h (n+1)

private theorem rankFourthDifference (a b c d f : ℕ → ℕ)
    (ab : RankDifference a b) (bc : RankDifference b c) (cd : RankDifference c d)
    (df : RankDifference d f)
    (rank : ∀ n : ℕ, 6*(a n : ℤ) = 5*(n:ℤ)*(n+1)*(n+2)+6*(n+1)) :
    ∀ n, f n = degreeFiveArtinRank n := by
  have z₀ := ab.1; have z₁ := bc.1; have z₂ := cd.1; have z₃ := df.1
  intro n
  rcases n with _ | n
  · have h := rank 0; norm_num at h; change f 0 = 1; omega
  rcases n with _ | n
  · have h₀ := rank 0; have h₁ := rank 1
    have e₀ := ab.2 0; have e₁ := bc.2 0; have e₂ := cd.2 0; have e₃ := df.2 0
    norm_num at h₀ h₁
    simp only [Nat.reduceAdd] at e₀ e₁ e₂ e₃
    change f 1=3
    omega
  rcases n with _ | n
  · have h₀ := rank 0; have h₁ := rank 1; have h₂ := rank 2
    have e₀ := ab.2 0; have e₁ := bc.2 0; have e₂ := cd.2 0; have e₃ := df.2 0
    have t₀ := ab.2 1; have t₁ := bc.2 1; have t₂ := cd.2 1; have t₃ := df.2 1
    norm_num at h₀ h₁ h₂
    simp only [Nat.reduceAdd] at e₀ e₁ e₂ e₃ t₀ t₁ t₂ t₃
    change f 2=1
    omega
  rcases n with _ | n
  · have h₀ := rank 0; have h₁ := rank 1; have h₂ := rank 2; have h₃ := rank 3
    have e₀ := ab.2 0; have e₁ := bc.2 0; have e₂ := cd.2 0; have e₃ := df.2 0
    have t₀ := ab.2 1; have t₁ := bc.2 1; have t₂ := cd.2 1; have t₃ := df.2 1
    have s₀ := ab.2 2; have s₁ := bc.2 2; have s₂ := cd.2 2; have s₃ := df.2 2
    norm_num at h₀ h₁ h₂ h₃
    simp only [Nat.reduceAdd] at e₀ e₁ e₂ e₃ t₀ t₁ t₂ t₃ s₀ s₁ s₂ s₃
    change f 3=0
    omega
  · change f (n+4) = 0
    have w : 6*(a (n+4):ℤ) - 4*(6*(a (n+3):ℤ)) + 6*(6*(a (n+2):ℤ)) -
        4*(6*(a (n+1):ℤ)) + 6*(a n:ℤ)=0 := by
      simp only [rank,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
      ring
    have e₀ := ab.2 n; have e₁ := ab.2 (n+1); have e₂ := ab.2 (n+2); have e₃ := ab.2 (n+3)
    have t₁ := bc.2 (n+1); have t₂ := bc.2 (n+2); have t₃ := bc.2 (n+3)
    have s₂ := cd.2 (n+2); have s₃ := cd.2 (n+3)
    have p₃ := df.2 (n+3)
    simp only [Nat.add_assoc, Nat.reduceAdd] at e₁ e₂ e₃ t₁ t₂ t₃ s₂ s₃ p₃
    omega

theorem homogeneous_adjoin_linear {I : Ideal S} (homI : I.IsHomogeneous A) (l : A 1) :
    (I ⊔ Ideal.span {l.val}).IsHomogeneous A := by
  refine homI.sup (Ideal.homogeneous_span A _ ?_)
  rintro x (rfl : x = l.val)
  exact ⟨1,l.property⟩

/-- The literal four-parameter quotient of a standard graded ring with
the quintic threefold Hilbert function has graded dimensions (1,3,1). -/
theorem degreeFive_quotientPiece_hilbert (I : Ideal S) (homI : I.IsHomogeneous A)
    (rank : ∀ n : ℕ, 6*(Module.finrank k (polynomialQuotientPiece I n):ℤ)
      = 5*(n:ℤ)*(n+1)*(n+2)+6*(n+1)) (x₀ x₁ x₂ x₃ : A 1) :
    let J := I ⊔ Ideal.span {x₀.val}
    let K := J ⊔ Ideal.span {x₁.val}
    let U := K ⊔ Ideal.span {x₂.val}
    let V := U ⊔ Ideal.span {x₃.val}
    IsRegular (Ideal.Quotient.mk I x₀.val) → IsRegular (Ideal.Quotient.mk J x₁.val) →
      IsRegular (Ideal.Quotient.mk K x₂.val) → IsRegular (Ideal.Quotient.mk U x₃.val) →
      ∀ n, Module.finrank k (polynomialQuotientPiece V n) = degreeFiveArtinRank n := by
  intro J K U V r₀ r₁ r₂ r₃
  let h (L : Ideal S) (n : ℕ) := Module.finrank k (polynomialQuotientPiece L n)
  have jh : J.IsHomogeneous A := homogeneous_adjoin_linear homI x₀
  have kh : K.IsHomogeneous A := homogeneous_adjoin_linear jh x₁
  have uh : U.IsHomogeneous A := homogeneous_adjoin_linear kh x₂
  exact rankFourthDifference (h I) (h J) (h K) (h U) (h V)
    (quotientPiece_hilbert_reduction I homI x₀ r₀) (quotientPiece_hilbert_reduction J jh x₁ r₁)
    (quotientPiece_hilbert_reduction K kh x₂ r₂) (quotientPiece_hilbert_reduction U uh x₃ r₃) rank

end FanoThreefolds.PanelB
end

section
open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj
universe u
namespace FanoThreefolds.PanelB

attribute [local instance] recognitionDivisorInvertible MvPolynomial.gradedAlgebra
@[instance_reducible] noncomputable local instance quinticFramedFormsMonoidal (Y : Scheme.{u}) :
    MonoidalCategory Y.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal Y.sheaf.obj Y.ringCatSheaf.property

/-- Evaluation in an actual trivializing section of the polarization on a
scheme. In degrees one and two these maps take the homogeneous product to
ordinary multiplication in Γ(Z,O_Z), also on nonreduced finite fibres. -/
theorem evaluation_in_frame {k : Type u} [Field k] {Z : Scheme.{u}}
    (j : Z ⟶ AlgebraicGeometry.Proj (polyGrading k 6)) [IsClosedImmersion j]
    (M : Z.Modules) [Stacks.Ample.IsInvertibleModule Z M] (e : degreeFiveTwist j 1 ≅ M)
    (b : Γ(M,⊤)) (frame : Stacks.ProjectiveFromSections.nvOpen M b = ⊤) :
    let A := polyGrading k 6
    let f := j ≫ projToSpecCoeff k 6
    letI := (ellipticGroundHom f).toAlgebra
    ∃ (v : A 1 →ₗ[k] Γ(Z,⊤)) (w : A 2 →ₗ[k] Γ(Z,⊤)),
      (∀ q, (v q) • b = e.hom.app ⊤ (degreeFiveFormRestriction j 1 q)) ∧
      (∀ q, w q=0 ↔ q.val ∈ idealOfClosedSubscheme A j) ∧
      ∀ a c : A 1, w ⟨a.val*c.val,SetLike.mul_mem_graded a.property c.property⟩=v a*v c := by
  classical
  intro A f
  letI := (ellipticGroundHom f).toAlgebra
  let F := LinearEquiv.ofBijective (ellipticFrameMap f M b) (ellipticFrameMap_bijective f M b frame)
  let β := polarizationProduct M b b
  letI : Stacks.Ample.IsInvertibleModule Z (M ⊗ M) :=
    inferInstanceAs (Stacks.Ample.IsInvertibleModule Z (Scheme.Modules.tensorObj M M))
  have full : Stacks.ProjectiveFromSections.nvOpen (M ⊗ M) β=⊤ := by
    have g := Stacks.SectionProduct.nvOpen_tensorSectionsAt M M b b
    change Stacks.ProjectiveFromSections.nvOpen (M ⊗ M) β =
      Stacks.ProjectiveFromSections.nvOpen M b ⊓ Stacks.ProjectiveFromSections.nvOpen M b at g
    exact g.trans ((inf_idem _).trans frame)
  let G := LinearEquiv.ofBijective (ellipticFrameMap f (M ⊗ M) β)
    (ellipticFrameMap_bijective f (M ⊗ M) β full)
  let T := degreeFiveTwist j (1:ℤ)
  let p := polynomialProductIso j 1 1
  let e₂ : degreeFiveTwist j 2 ≅ M ⊗ M := p.symm ≪≫ (e ⊗ᵢ e)
  let α := (globalSectionsOverFieldMap k f e.hom).hom
  let δ := (globalSectionsOverFieldMap k f e₂.hom).hom
  let v := (F.symm.toLinearMap.comp α).comp (degreeFiveFormRestriction j 1)
  let w := (G.symm.toLinearMap.comp δ).comp (degreeFiveFormRestriction j 2)
  have value (q : A 1) : v q • b = e.hom.app ⊤ (degreeFiveFormRestriction j 1 q) :=
    F.apply_symm_apply _
  refine ⟨v,w,value,fun q => ?_,fun a c => ?_⟩
  · have kernel : w q=0 ↔ degreeFiveFormRestriction j 2 q=0 := by
      constructor
      · intro zero
        have z : e₂.hom.app ⊤ (degreeFiveFormRestriction j 2 q)=0 :=
          (G.apply_symm_apply _).symm.trans ((congrArg G zero).trans (map_zero G))
        exact Scheme.Modules.hom_app_injective e₂ (op ⊤) (z.trans (map_zero _).symm)
      · intro zero
        change G.symm (δ (degreeFiveFormRestriction j 2 q))=0
        rw [zero,map_zero,map_zero]
    exact kernel.trans (formRestriction_zero_iff_mem_ideal j 2 q)
  · apply G.injective
    change G (G.symm _) = (v a*v c) • β
    rw [G.apply_symm_apply]
    change e₂.hom.app ⊤ (degreeFiveFormRestriction j 2 _) = (v a*v c) • polarizationProduct M b b
    rw [← Stacks.SectionProduct.tensorSectionsAt_smul_smul M M (v a) (v c) b b,value,value]
    change (e.hom ⊗ₘ e.hom).app ⊤ (p.inv.app ⊤ (degreeFiveFormRestriction j 2 _)) = _
    rw [←degreeFive_pulled_product j 1 1 a c,Scheme.Modules.app_inv_app]
    exact Stacks.SheafOfModules.tensorSections_tensorMapAt Z.sheaf.obj Z.ringCatSheaf.property
      (op ⊤) T M T M e.hom e.hom (degreeFiveFormRestriction j 1 a) (degreeFiveFormRestriction j 1 c)

end FanoThreefolds.PanelB
end

section
open MvPolynomial Module
universe u v
namespace FanoThreefolds.PanelB
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type u} [Field k]
local notation "S" => MvPolynomial (Fin 7) k
local notation "A" => homogeneousSubmodule (Fin 7) k

noncomputable abbrev linearFormsProduct (s t : A 1) : A 2 :=
  ⟨s.val*t.val,SetLike.mul_mem_graded s.property t.property⟩

/-- In the actual quotient by the frame l, the degree-two kernel is measured
by the single functional on the finite cut. This equality, on *every* degree
two polynomial, uses both the scheme equations and regular division. -/
theorem framed_quadratic_ker {E : Type v} [CommRing E] [Algebra k E]
    (I : Ideal S) (homI : I.IsHomogeneous A) (l : A 1) (reg : IsRegular (Ideal.Quotient.mk I l.val))
    (v : A 1 →ₗ[k] E) (w : A 2 →ₗ[k] E) (socleFunctional : E →ₗ[k] k) (unit : v l=1)
    (ker : ∀ q : A 2, w q=0 ↔ q.val ∈ I)
    (mul : ∀ a c : A 1, w (linearFormsProduct a c)=v a*v c)
    (codim : LinearMap.ker socleFunctional = LinearMap.range v) :
    ∀ q : A 2, Ideal.Quotient.mk (I ⊔ Ideal.span {l.val}) q.val = 0 ↔ socleFunctional (w q) = 0 := by
  let V := I ⊔ Ideal.span {l.val}
  let m := Ideal.Quotient.mk I
  let π := Ideal.Quotient.mk V
  let r := polynomialLinearReduction I homI l reg
  have fact (c : A 1) : w (linearFormsProduct c l)=v c := by rw [mul,unit,mul_one]
  intro q
  constructor
  · intro h
    have zero : r.reduce 2 (quotientForm I 2 q)=0 := Subtype.ext h
    obtain ⟨s,hs⟩ := (r.exact 1 _).1 zero
    obtain ⟨c,rfl⟩ := quotientForm_onto I 1 s
    have eq : m l.val*m c.val=m q.val := congrArg Subtype.val hs
    have van : q.val-c.val*l.val ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by
      change m (q.val-c.val*l.val)=0
      rw [map_sub,map_mul,mul_comm (m c.val),eq,sub_self])
    have hq : w q=v c := (sub_eq_zero.mp ((w.map_sub q (linearFormsProduct c l)).symm.trans
      ((ker _).2 van))).trans (fact c)
    apply LinearMap.mem_ker.mp
    rw [codim,hq]
    exact ⟨c,rfl⟩
  · intro h
    have member : w q ∈ LinearMap.range v := codim ▸ (LinearMap.mem_ker.mpr h)
    obtain ⟨c,hc⟩ := member
    have zero : w (q-linearFormsProduct c l)=0 := by rw [map_sub,fact,hc,sub_self]
    have base := (ker _).1 zero
    have inV : q.val-c.val*l.val ∈ V := (le_sup_left : I ≤ V) base
    have lmem : l.val ∈ V := (le_sup_right : Ideal.span {l.val} ≤ V)
      (Ideal.subset_span (Set.mem_singleton _))
    have factor : c.val*l.val ∈ V := V.mul_mem_left _ lmem
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (by simpa only [sub_add_cancel] using V.add_mem inV factor)

/-- Lift an orthonormal basis of the actual length-five multiplication
pairing to three linear polynomials in the original seven variables. In the
literal Artinian quotient their squares agree and are nonzero, their cross
products vanish, and their degree-one classes are linearly independent. -/
theorem lift_framed_ternary_table {E : Type v} [CommRing E] [Algebra k E]
    (I : Ideal S) (homI : I.IsHomogeneous A) (l : A 1) (reg : IsRegular (Ideal.Quotient.mk I l.val))
    (v : A 1 →ₗ[k] E) (w : A 2 →ₗ[k] E) (socleFunctional : E →ₗ[k] k) (unit : v l=1)
    (ker : ∀ q : A 2, w q=0 ↔ q.val ∈ I)
    (mul : ∀ a c : A 1, w (linearFormsProduct a c)=v a*v c)
    (W : Submodule k E) (codim : LinearMap.ker socleFunctional = W) (range : LinearMap.range v=W)
    (one : (1:E) ∈ W) (K : Submodule k W) (B : LinearMap.BilinForm k (W ⧸ K))
    (t : Basis (Fin 3) k (W ⧸ K))
    (pair : ∀ a b : W, B (K.mkQ a) (K.mkQ b)=socleFunctional (a.val*b.val))
    (ortho : ∀ i j, B (t i) (t j)=if i=j then 1 else 0) :
    let V := I ⊔ Ideal.span {l.val}
    let π := Ideal.Quotient.mk V
    ∃ y : Fin 3 → A 1,
      let a := fun i => π (y i).val
      (∀ i j, a i*a j = if i=j then a 0*a 0 else 0) ∧
      a 0*a 0≠0 ∧ LinearIndependent k (fun i => quotientForm V 1 (y i)) := by
  classical
  intro V π
  choose t' ht using (fun i => K.mkQ_surjective (t i))
  choose y hy using (fun i => (show (t' i).val ∈ LinearMap.range v from range.symm ▸ (t' i).property))
  let a := fun i => π (y i).val
  let q := fun i j => linearFormsProduct (y i) (y j)
  have table (i j : Fin 3) : socleFunctional (w (q i j)) = if i=j then 1 else 0 := by
    rw [show w (q i j)=v (y i)*v (y j) from mul _ _,hy,hy,←pair,ht,ht,ortho]
  have z := framed_quadratic_ker I homI l reg v w socleFunctional unit ker mul (codim.trans range.symm)
  have law (i j : Fin 3) : a i*a j = if i=j then a 0*a 0 else 0 := by
    by_cases h : i=j
    · subst j
      rw [if_pos rfl]
      have hz : socleFunctional (w (q i i-q 0 0))=0 := by rw [map_sub,map_sub,table,table]; simp
      have out := (z _).2 hz
      change π ((y i).val*(y i).val-(y 0).val*(y 0).val)=0 at out
      exact sub_eq_zero.mp (by simpa only [map_sub,map_mul] using out)
    · rw [if_neg h]
      have hz := (z (q i j)).2 ((table i j).trans (if_neg h))
      exact (π.map_mul _ _).symm.trans hz
  have nz : a 0*a 0≠0 := by
    intro zero
    have h := (z (q 0 0)).1 ((π.map_mul _ _).trans zero)
    have value : socleFunctional (w (q 0 0)) = 1 := (table 0 0).trans (if_pos rfl)
    exact one_ne_zero (value.symm.trans h)
  refine ⟨y,law,nz,Fintype.linearIndependent_iff.mpr ?_⟩
  intro c hc j
  have h := congrArg (polynomialQuotientPiece V 1).subtype hc
  simp only [map_sum,map_smul,map_zero] at h
  change ∑ i, c i • a i = 0 at h
  have eval : ∑ i, c i • (a i * a j) = c j • (a 0*a 0) := by
    rw [Finset.sum_eq_single j,law j j,if_pos rfl]
    · intro i _ hij
      rw [law i j,if_neg hij,smul_zero]
    · simp
  have sm : c j • (a 0*a 0)=0 := by
    calc
      _ = ∑ i, c i • (a i * a j) := eval.symm
      _ = (∑ i, c i • a i)*a j := by rw [Finset.sum_mul]; simp only [smul_mul_assoc]
      _ = 0 := by rw [h,zero_mul]
  exact (smul_eq_zero.mp sm).resolve_right nz

end FanoThreefolds.PanelB
end

section
open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite Module
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj
universe u
namespace FanoThreefolds.PanelB
attribute [local instance] recognitionDivisorInvertible MvPolynomial.gradedAlgebra
@[instance_reducible] noncomputable local instance framCurveReductionTensor (Y : Scheme.{u}) :
    MonoidalCategory Y.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal Y.sheaf.obj Y.ringCatSheaf.property

/-- On the last finite hyperplane cut, divide the *actual* embedded
polynomial sections by the chosen frame. This identifies their range with
the W in the elliptic multiplication pairing, even if the finite cut is
nonreduced and the linear restriction to it is incomplete. -/
theorem framed_curve_reduction {k : Type u} [Field k] {Y Z : Scheme.{u}}
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 6)) [IsClosedImmersion j]
    (f : Y ⟶ Spec (.of k)) (o : Z ⟶ Y) [IsClosedImmersion o]
    (structureTriangle : (o ≫ j) ≫ projToSpecCoeff k 6 = o ≫ f) (L : Y.Modules)
    (e : degreeFiveTwist j 1 ≅ L) (onto : Function.Surjective (degreeFiveFormRestriction j 1))
    (b : Γ(L,⊤)) (l : polyGrading k 6 1) (pin : e.hom.app ⊤ (degreeFiveFormRestriction j 1 l)=b)
    (reg : IsRegular (Ideal.Quotient.mk (idealOfClosedSubscheme (polyGrading k 6) (o ≫ j)) l.val))
    [Stacks.Ample.IsInvertibleModule Z ((Scheme.Modules.pullback o).obj L)] :
    let M := (Scheme.Modules.pullback o).obj L
    let b' := pullbackSectionTop o L b
    let p := o ≫ f
    letI := (ellipticGroundHom p).toAlgebra
    let W := (LinearMap.range (recognitionRestriction f L o)).comap (ellipticFrameMap p M b')
    ∀ (full : Stacks.ProjectiveFromSections.nvOpen M b' = ⊤)
      (one : (1 : Γ(Z,⊤)) ∈ W) (socleFunctional : Γ(Z,⊤) →ₗ[k] k), LinearMap.ker socleFunctional=W →
      let K : Submodule k W := Submodule.span k {(⟨1,one⟩ : W)}
      ∀ (B : LinearMap.BilinForm k (W ⧸ K)) (t : Basis (Fin 3) k (W ⧸ K)),
        (∀ x y : W, B (K.mkQ x) (K.mkQ y)=socleFunctional (x.val*y.val)) →
        (∀ i j, B (t i) (t j) = if i=j then 1 else 0) →
        let V := idealOfClosedSubscheme (polyGrading k 6) (o ≫ j) ⊔ Ideal.span {l.val}
        let π := Ideal.Quotient.mk V
        ∃ y : Fin 3 → polyGrading k 6 1, let a := fun i => π (y i).val
          (∀ i j, a i*a j = if i=j then a 0*a 0 else 0) ∧ a 0*a 0≠0 ∧
            LinearIndependent k (fun i => quotientForm V 1 (y i)) := by
  classical
  intro M b' p
  letI := (ellipticGroundHom p).toAlgebra
  intro W full one socleFunctional ker K B t hp ho V π
  let A := polyGrading k 6
  let I := idealOfClosedSubscheme A (o ≫ j)
  let T : (AlgebraicGeometry.Proj A).Modules := twistingSheaf A 1
  let eZ := (Scheme.Modules.pullbackComp o j).symm.app T ≪≫ (Scheme.Modules.pullback o).mapIso e
  let data (s : Z ⟶ Spec (.of k)) :=
    letI := (ellipticGroundHom s).toAlgebra
    ∃ (v : A 1 →ₗ[k] Γ(Z,⊤)) (w : A 2 →ₗ[k] Γ(Z,⊤)),
      (∀ q, ellipticFrameMap s M b' (v q) = eZ.hom.app ⊤ (degreeFiveFormRestriction (o ≫ j) 1 q)) ∧
      (∀ q : A 2, w q=0 ↔ q.val ∈ I) ∧ ∀ a c : A 1, w (linearFormsProduct a c)=v a*v c
  have fromPlane : data ((o ≫ j) ≫ projToSpecCoeff k 6) := evaluation_in_frame (o ≫ j) M eZ b' full
  have ground : (o ≫ j) ≫ projToSpecCoeff k 6 = p := structureTriangle
  obtain ⟨v,w,hv,hw,hm⟩ := Eq.mp (congrArg data ground) fromPlane
  let F := ellipticFrameMap p M b'
  let R := recognitionRestriction f L o
  have frameInj := (ellipticFrameMap_bijective p M b' full).1
  have range : LinearMap.range v = W := by
    ext x
    constructor
    · rintro ⟨a,rfl⟩
      refine ⟨e.hom.app ⊤ (degreeFiveFormRestriction j 1 a),?_⟩
      exact (represented_section_on_cut j o L e a _ rfl).symm.trans (hv a).symm
    · rintro ⟨c,hc⟩
      obtain ⟨a,ha⟩ := onto (e.inv.app ⊤ c)
      have represented := (congrArg (e.hom.app ⊤) ha).trans (Scheme.Modules.app_inv_app e.symm ⊤ c)
      refine ⟨a,frameInj ?_⟩
      exact (hv a).trans ((represented_section_on_cut j o L e a c represented).trans hc)
  have frameOne : F 1 = b' := one_smul Γ(Z,⊤) (show Γ(M,⊤) from b')
  have unit : v l=1 := frameInj ((hv l).trans ((represented_section_on_cut j o L e l b pin).trans frameOne.symm))
  exact lift_framed_ternary_table I (idealOfClosedSubscheme_isHomogeneous _ _) l reg
    v w socleFunctional unit hw hm W ker range one K B t hp ho

end FanoThreefolds.PanelB
end

section
open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj
universe u
namespace FanoThreefolds.PanelB
attribute [local instance] recognitionDivisorInvertible MvPolynomial.gradedAlgebra
@[instance_reducible] noncomputable local instance fourParameterMonoidal (Y : Scheme.{u}) :
    MonoidalCategory Y.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal Y.sheaf.obj Y.ringCatSheaf.property

/-- Four genuine regular linear parameters of the *actual* original-k
homogeneous coordinate ring of any supplied complete degree-five embedding.
The first three cut out the saturated ideal of a nonempty finite scheme
of length five; the fourth is a frame on this very finite scheme. -/
theorem degreeFive_framed_regular_parameters {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X=3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (hH : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H)
    (ample : Scheme.Modules.IsAmple X H) (sq : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
    (d : selfIntersectionNumber k s (𝟙 X) 3 hd.le H=5)
    (primitive : Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H hH)))
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6)) [IsClosedImmersion j]
    (structureTriangle : j ≫ projToSpecCoeff k 6 = s) (e : degreeFiveTwist j 1 ≅ H)
    (linear : Function.Surjective (pullbackSectionTop j (twistingSheaf (polyGrading k 6) 1))) :
    let A := polyGrading k 6
    let I := idealOfClosedSubscheme A j
    ∃ x₀ x₁ x₂ x₃ : A 1,
      let J := I ⊔ Ideal.span {x₀.val}
      let K := J ⊔ Ideal.span {x₁.val}
      let U := K ⊔ Ideal.span {x₂.val}
      IsRegular (Ideal.Quotient.mk I x₀.val) ∧ IsRegular (Ideal.Quotient.mk J x₁.val) ∧
      IsRegular (Ideal.Quotient.mk K x₂.val) ∧ IsRegular (Ideal.Quotient.mk U x₃.val) ∧
      (∃ (Z : Scheme.{u}) (m : Z ⟶ AlgebraicGeometry.Proj A) (cl : IsClosedImmersion m),
        letI : IsClosedImmersion m := cl
        let f := m ≫ projToSpecCoeff k 6
        letI := (ellipticGroundHom f).toAlgebra
        IsFinite f ∧ Module.finrank k Γ(Z,⊤) = 5 ∧ U = idealOfClosedSubscheme A m) ∧
      let V := U ⊔ Ideal.span {x₃.val}
      let π := Ideal.Quotient.mk V
      ∃ y : Fin 3 → A 1, let a := fun i => π (y i).val
        (∀ i j, a i*a j = if i=j then a 0*a 0 else 0) ∧ a 0*a 0≠0 ∧
          LinearIndependent k (fun i => quotientForm V 1 (y i)) := by
  classical
  intro A I
  let p := projToSpecCoeff k 6
  let T : (AlgebraicGeometry.Proj A).Modules := twistingSheaf A 1
  have onto (n : ℕ) := degreeFive_all_forms_restrict s hd H hH ample sq d primitive.2 j structureTriangle e linear n
  have hv (n : ℤ) (q : ℕ) (positive : 0<q) (below : q<3) :
      Subsingleton (cohomologyOverField k (j ≫ p) (degreeFiveTwist j n) q) := by
    rw [show j ≫ p=s from structureTriangle]
    exact (cohomologyOverFieldIso k s (polynomialPullbackTwistPower j H e n) q
      ).toLinearEquiv.toEquiv.subsingleton_congr.mpr
      (indexTwoIntermediateCohomology s hd H ample sq n q positive below)
  obtain ⟨t,_,rt,integralD,b,rz,integralC⟩ :=
    degreeFive_exists_integral_pair s hd H hH ample sq d primitive
  let D := zeroScheme X H (t.eval (op ⊤))
  let i := D.subschemeι
  let G := (Scheme.Modules.pullback i).obj H
  let jD := i ≫ j
  letI : IsIntegral D.subscheme := integralD
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i H
  let eD : degreeFiveTwist jD 1 ≅ G := (Scheme.Modules.pullbackComp i j).symm.app T ≪≫
    (Scheme.Modules.pullback i).mapIso e
  obtain ⟨x₀,_,reg₀,eq₀⟩ := represent_embedded_regular_member j H e onto t rt
  have idD := eq₀ (inferInstance : Nonempty D.subscheme)
  have ontoD := embedded_cut_forms_onto j H e onto (fun n => hv n 1 (by decide) (by decide)) t rt
  have h1D := embedded_cut_middle_vanishing j H e hv t rt
  let z := Stacks.SheafOfModules.sectionsOfTop G (pullbackGlobalSections i H b)
  let C := zeroScheme D.subscheme G (z.eval (op ⊤))
  let g := C.subschemeι
  let N := (Scheme.Modules.pullback g).obj G
  let jC := g ≫ jD
  let q := g ≫ i ≫ s
  letI : IsIntegral C.subscheme := integralC
  letI : IsProper (i ≫ s) := inferInstanceAs (IsProper (D.subschemeι ≫ s))
  letI : IsProper q := inferInstanceAs (IsProper (C.subschemeι ≫ i ≫ s))
  letI : Stacks.Ample.IsInvertibleModule C.subscheme N := isInvertible_pullbackObj g G
  let eC : degreeFiveTwist jC 1 ≅ N := (Scheme.Modules.pullbackComp g jD).symm.app T ≪≫
    (Scheme.Modules.pullback g).mapIso eD
  obtain ⟨x₁,_,reg₁,eq₁⟩ := represent_embedded_regular_member jD G eD ontoD z rz
  have idC := eq₁ (inferInstance : Nonempty C.subscheme)
  have ontoC := embedded_cut_forms_onto jD G eD ontoD h1D z rz
  obtain ⟨dim,_,gen,deg⟩ := quadricsRegularSectionCurve s hd H ample sq t rt z rz
  have rank₅ : Module.finrank k (globalSectionsOverField k q N)=5 := by
    have h := (quadricsRegularPairRestriction s hd H ample sq t rt z rz).2
    change (Module.finrank k (globalSectionsOverField k q N) : ℤ) = _ at h
    omega
  obtain ⟨a,c,ra,artin⟩ := ellipticQuintic_artin_reduction q dim gen N (deg.trans d) rank₅
  let F := zeroScheme C.subscheme N (a.eval (op ⊤))
  let o := F.subschemeι
  let M := (Scheme.Modules.pullback o).obj N
  let jF := o ≫ jC
  let f := o ≫ q
  letI : Stacks.Ample.IsInvertibleModule F.subscheme M := isInvertible_pullbackObj o N
  letI := (ellipticGroundHom f).toAlgebra
  have full : Stacks.ProjectiveFromSections.nvOpen M (pullbackSectionTop o N c) = ⊤ := artin.1
  have len : Module.finrank k Γ(F.subscheme,⊤) = 5 := artin.2.1
  have ne : Nonempty F.subscheme := by
    by_contra empty
    letI : IsEmpty F.subscheme := not_nonempty_iff.mp empty
    rw [Module.finrank_zero_of_subsingleton] at len
    contradiction
  letI : Stacks.Divisors.IsEffectiveCartierDivisor F :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection C.subscheme N a).2 ra
  have finite : IsFinite f := isFinite_divisorSubscheme k q dim.le F
  have triangle : jF ≫ p=f := by
    dsimp only [jF,jC,jD,f,q]
    simp only [Category.assoc,show j ≫ p=s from structureTriangle]
  let eF : degreeFiveTwist jF 1 ≅ M := (Scheme.Modules.pullbackComp o jC).symm.app T ≪≫
    (Scheme.Modules.pullback o).mapIso eC
  obtain ⟨x₂,_,reg₂,eq₂⟩ := represent_embedded_regular_member jC N eC ontoC a ra
  have idF := eq₂ ne
  obtain ⟨x₃,hx₃⟩ := ontoC 1 (eC.inv.app ⊤ c)
  have pin := (congrArg (eC.hom.app ⊤) hx₃).trans (Scheme.Modules.app_inv_app eC.symm ⊤ c)
  have pinF : eF.hom.app ⊤ (degreeFiveFormRestriction jF 1 x₃) = pullbackSectionTop o N c :=
    represented_section_on_cut jC o N eC x₃ c pin
  have reg₃ := frame_form_is_regular_on_coordinate_ring jF M eF (pullbackSectionTop o N c) full x₃ pinF
  change idealOfClosedSubscheme A jD = I ⊔ Ideal.span {x₀.val} at idD
  change idealOfClosedSubscheme A jC = idealOfClosedSubscheme A jD ⊔ Ideal.span {x₁.val} at idC
  change idealOfClosedSubscheme A jF = idealOfClosedSubscheme A jC ⊔ Ideal.span {x₂.val} at idF
  have integralTable := artin.2.2.2
  obtain ⟨one,socleFunctional,ker,B,v,formula,delta⟩ := integralTable
  have table := framed_curve_reduction jC q o triangle N eC (ontoC 1) c x₃ pin reg₃
    full one socleFunctional ker B v formula delta
  refine ⟨x₀,x₁,x₂,x₃,reg₀,?_,?_,?_,⟨F.subscheme,jF,inferInstance,?_,?_,?_⟩,?_⟩
  · rw [←idD]; exact reg₁
  · rw [←idD,←idC]; exact reg₂
  · rw [←idD,←idC,←idF]; exact reg₃
  · exact triangle.symm ▸ finite
  · change @Module.finrank k Γ(F.subscheme,⊤) _ _ (ellipticGroundHom (jF ≫ p)).toAlgebra.toModule = 5
    rw [triangle]
    exact len
  · rw [←idD,←idC,←idF]
  · rw [←idD,←idC,←idF]
    exact table

/-- Four genuine regular linear parameters of the *actual* original-k
homogeneous coordinate ring of any supplied complete degree-five embedding.
The first three cut out the saturated ideal of a nonempty finite scheme
of length five; the fourth is a frame on this very finite scheme. -/
theorem degreeFive_four_regular_parameters {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X=3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (hH : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H)
    (ample : Scheme.Modules.IsAmple X H) (sq : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
    (d : selfIntersectionNumber k s (𝟙 X) 3 hd.le H=5)
    (primitive : Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H hH)))
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6)) [IsClosedImmersion j]
    (structureTriangle : j ≫ projToSpecCoeff k 6 = s) (e : degreeFiveTwist j 1 ≅ H)
    (linear : Function.Surjective (pullbackSectionTop j (twistingSheaf (polyGrading k 6) 1))) :
    let A := polyGrading k 6
    let I := idealOfClosedSubscheme A j
    ∃ x₀ x₁ x₂ x₃ : A 1,
      let J := I ⊔ Ideal.span {x₀.val}
      let K := J ⊔ Ideal.span {x₁.val}
      let U := K ⊔ Ideal.span {x₂.val}
      IsRegular (Ideal.Quotient.mk I x₀.val) ∧ IsRegular (Ideal.Quotient.mk J x₁.val) ∧
      IsRegular (Ideal.Quotient.mk K x₂.val) ∧ IsRegular (Ideal.Quotient.mk U x₃.val) ∧
      ∃ (Z : Scheme.{u}) (m : Z ⟶ AlgebraicGeometry.Proj A) (cl : IsClosedImmersion m),
        letI : IsClosedImmersion m := cl
        let f := m ≫ projToSpecCoeff k 6
        letI := (ellipticGroundHom f).toAlgebra
        IsFinite f ∧ Module.finrank k Γ(Z,⊤) = 5 ∧ U = idealOfClosedSubscheme A m := by
  obtain ⟨x₀,x₁,x₂,x₃,r₀,r₁,r₂,r₃,finite,_⟩ :=
    degreeFive_framed_regular_parameters s hd H hH ample sq d primitive j structureTriangle e linear
  exact ⟨x₀,x₁,x₂,x₃,r₀,r₁,r₂,r₃,finite⟩

end FanoThreefolds.PanelB
end

section
open AlgebraicGeometry CategoryTheory MonoidalCategory MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj

universe u
namespace FanoThreefolds.PanelB
attribute [local instance] MvPolynomial.gradedAlgebra
@[instance_reducible] noncomputable local instance artinianQuotientMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

variable {k : Type u} [Field k]
local notation "S" => MvPolynomial (Fin 7) k
local notation "A" => homogeneousSubmodule (Fin 7) k

/-- The actual ring, as vector space, is the sum of its first three graded
pieces when every higher piece vanishes. The map adds actual quotient classes. -/
noncomputable def quotientTruncationEquiv (I : Ideal S) (homI : I.IsHomogeneous A)
    (high : ∀ n, 3 ≤ n → Module.finrank k (polynomialQuotientPiece I n)=0) :
    (polynomialQuotientPiece I 0 × polynomialQuotientPiece I 1 × polynomialQuotientPiece I 2) ≃ₗ[k]
      S ⧸ I := by
  classical
  let P := polynomialQuotientPiece I
  let mk := Ideal.Quotient.mk I
  let f : (P 0 × P 1 × P 2) →ₗ[k] S ⧸ I :=
    { toFun := fun v => v.1.val+v.2.1.val+v.2.2.val
      map_add' := by intro v w; change (_+_)+(_+_)+(_+_) = (_+_+_)+(_+_+_); abel
      map_smul' := by intro c v; change c • _ + c • _ + c • _ = c • (_+_+_); simp only [smul_add] }
  apply LinearEquiv.ofBijective f
  constructor
  · apply (injective_iff_map_eq_zero _).2
    rintro ⟨x,y,z⟩ eq
    obtain ⟨a,rfl⟩ := quotientForm_onto I 0 x
    obtain ⟨b,rfl⟩ := quotientForm_onto I 1 y
    obtain ⟨c,rfl⟩ := quotientForm_onto I 2 z
    change mk a.val + mk b.val + mk c.val = 0 at eq
    have mem : a.val+b.val+c.val ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by simpa only [map_add] using eq)
    have each (n : ℕ) : GradedRing.proj A n (a.val+b.val+c.val) ∈ I := (homI.mem_iff A).1 mem n
    have same (n : ℕ) (s : A n) : GradedRing.proj A n s.val = s.val :=
      DirectSum.decompose_of_mem_same A s.property
    have other {n m : ℕ} (s : A n) (h : n≠m) : GradedRing.proj A m s.val = 0 :=
      DirectSum.decompose_of_mem_ne A s.property h
    apply Prod.ext
    · apply Subtype.ext
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      change a.val ∈ I
      simpa only [map_add,same 0 a,other b (by decide : 1≠0),other c (by decide : 2≠0),add_zero] using each 0
    · apply Prod.ext
      · apply Subtype.ext
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        change b.val ∈ I
        simpa only [map_add,other a (by decide : 0≠1),same 1 b,other c (by decide : 2≠1),zero_add,add_zero] using each 1
      · apply Subtype.ext
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        change c.val ∈ I
        simpa only [map_add,other a (by decide : 0≠2),other b (by decide : 1≠2),same 2 c,zero_add] using each 2
  · apply LinearMap.range_eq_top.mp
    apply top_unique
    intro v _
    obtain ⟨s,rfl⟩ := Ideal.Quotient.mk_surjective (I:=I) v
    have summand (n : ℕ) (q : A n) : mk q.val ∈ LinearMap.range f := by
      by_cases low : n < 3
      · interval_cases n
        · exact ⟨(quotientForm I 0 q,0,0),by change mk q.val+0+0=_; simp⟩
        · exact ⟨(0,quotientForm I 1 q,0),by change 0+mk q.val+0=_; simp⟩
        · exact ⟨(0,0,quotientForm I 2 q),by change 0+0+mk q.val=_; simp⟩
      · letI : Subsingleton (P n) := Module.finrank_zero_iff.mp (high n (by omega))
        have hz : mk q.val = 0 := congrArg Subtype.val (Subsingleton.elim (quotientForm I n q) 0)
        rw [hz]
        exact (LinearMap.range f).zero_mem
    change mk s ∈ LinearMap.range f
    rw [←DirectSum.sum_support_decompose A s,map_sum]
    exact (LinearMap.range f).sum_mem fun i _ => summand i _

theorem quintic_hilbert_isArtinian (I : Ideal S) (homI : I.IsHomogeneous A)
    (h : ∀ n, Module.finrank k (polynomialQuotientPiece I n)=degreeFiveArtinRank n) :
    Module.Finite k (S ⧸ I) ∧ IsArtinianRing (S ⧸ I) ∧ Module.finrank k (S ⧸ I)=5 := by
  let e := quotientTruncationEquiv I homI fun n hn => by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
    simpa only [degreeFiveArtinRank] using h (m+3)
  letI : Module.Finite k (S ⧸ I) := Module.Finite.of_surjective e.toLinearMap e.surjective
  refine ⟨inferInstance,isArtinian_of_tower k inferInstance,?_⟩
  rw [←e.finrank_eq,Module.finrank_prod,Module.finrank_prod,h,h,h]
  rfl

/-- The genuine coordinate algebra of the supplied complete intrinsic
degree-five embedding admits four regular linear parameters. Its actual
quotient by these parameters is Artinian of dimension five over the original
field, with Hilbert function (1,3,1). -/
theorem degreeFive_actual_artinian_reduction [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X=3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (hH : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H)
    (ample : Scheme.Modules.IsAmple X H) (sq : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
    (d : selfIntersectionNumber k s (𝟙 X) 3 hd.le H=5)
    (primitive : Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H hH)))
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6)) [IsClosedImmersion j]
    (structureTriangle : j ≫ projToSpecCoeff k 6 = s) (e : degreeFiveTwist j 1 ≅ H)
    (linear : Function.Surjective (pullbackSectionTop j (twistingSheaf (polyGrading k 6) 1))) :
    let I := idealOfClosedSubscheme (polyGrading k 6) j
    ∃ x₀ x₁ x₂ x₃ : A 1,
      let J := I ⊔ Ideal.span {x₀.val}
      let K := J ⊔ Ideal.span {x₁.val}
      let U := K ⊔ Ideal.span {x₂.val}
      let V := U ⊔ Ideal.span {x₃.val}
      IsRegular (Ideal.Quotient.mk I x₀.val) ∧ IsRegular (Ideal.Quotient.mk J x₁.val) ∧
      IsRegular (Ideal.Quotient.mk K x₂.val) ∧ IsRegular (Ideal.Quotient.mk U x₃.val) ∧
      Module.Finite k (S ⧸ V) ∧ IsArtinianRing (S ⧸ V) ∧ Module.finrank k (S ⧸ V)=5 ∧
      ∀ n, Module.finrank k (polynomialQuotientPiece V n)=degreeFiveArtinRank n := by
  intro I
  obtain ⟨x₀,x₁,x₂,x₃,r₀,r₁,r₂,r₃,_⟩ :=
    degreeFive_four_regular_parameters s hd H hH ample sq d primitive j structureTriangle e linear
  refine ⟨x₀,x₁,x₂,x₃,r₀,r₁,r₂,r₃,?_⟩
  have hom : I.IsHomogeneous A := idealOfClosedSubscheme_isHomogeneous _ j
  have ht := degreeFive_quotientPiece_hilbert I hom
    (degreeFive_coordinate_hilbert s hd H hH ample sq d primitive.2 j structureTriangle e linear)
    x₀ x₁ x₂ x₃ r₀ r₁ r₂ r₃
  have hf := quintic_hilbert_isArtinian _
    (homogeneous_adjoin_linear (homogeneous_adjoin_linear (homogeneous_adjoin_linear
      (homogeneous_adjoin_linear hom x₀) x₁) x₂) x₃) ht
  exact ⟨hf.1,hf.2.1,hf.2.2,ht⟩

end FanoThreefolds.PanelB
end
end

