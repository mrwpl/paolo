import FanoThreefolds.DegreeOneSectionRingCohomology
import FanoThreefolds.RecognitionSectionsCohomology
import StacksFrontier.AlgebraicGeometry.AmpleH1Vanishing.Basic
import StacksFrontier.AlgebraicGeometry.ClosedImmersionEuler.Basic
import StacksFrontier.AlgebraicGeometry.ModuleLimits.Invertible
import StacksFrontier.AlgebraicGeometry.RelativeVeryAmple.TensorPower
import StacksFrontier.AlgebraicGeometry.TopDegreeCoherentFiniteness.SupportedDevissage

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite

universe u
namespace FanoThreefolds.PanelE.GenusBound.Movable

attribute [local instance] recognitionDivisorInvertible
@[instance_reducible] noncomputable local instance movableTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X C : Scheme.{u}}

private theorem van_of_iso (p : X ⟶ Spec (.of k)) {L M : X.Modules} (e : L ≅ M) {q : ℕ}
    (v : Subsingleton (cohomologyOverField k p L q)) :
    Subsingleton (cohomologyOverField k p M q) :=
  (cohomologyOverFieldIso k p e q).toLinearEquiv.toEquiv.subsingleton_congr.mp v

private theorem van_quotient (p : X ⟶ Spec (.of k)) [IsProper p] {S : ShortComplex X.Modules}
    (ses : S.ShortExact) (q : ℕ) (vm : Subsingleton (cohomologyOverField k p S.X₂ q))
    (vl : Subsingleton (cohomologyOverField k p S.X₁ (q+1))) :
    Subsingleton (cohomologyOverField k p S.X₃ q) := by
  obtain ⟨_,_,_,exact₂,_⟩ := exists_cohomologyOverField_longExactSequence k p ses
  have onto : Function.Surjective (cohomologyOverFieldMap k p S.g q).hom :=
    fun y => (exact₂ q y).mp (vl.elim _ _)
  refine ⟨fun a b => ?_⟩
  obtain ⟨x,rfl⟩ := onto a
  obtain ⟨y,rfl⟩ := onto b
  exact congrArg (cohomologyOverFieldMap k p S.g q).hom (vm.elim x y)

set_option maxHeartbeats 500000 in
/-- Vanishing in degree one descends to every closed subscheme of a proper
scheme of dimension at most one, including nonreduced closed subschemes. -/
theorem h1_closed (p : X ⟶ Spec (.of k)) [IsProper p] (dim : topologicalKrullDim X ≤ 1)
    (i : C ⟶ X) [IsClosedImmersion i] (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]
    (v : Subsingleton (cohomologyOverField k p L 1)) :
    Subsingleton (cohomologyOverField k (i ≫ p) ((Scheme.Modules.pullback i).obj L) 1) := by
  let I := Stacks.ClosedImmersion.idealSheaf i.toLRSHom.toShHom
  let O := _root_.SheafOfModules.unit X.ringCatSheaf
  let OC := _root_.SheafOfModules.unit C.ringCatSheaf
  let B := (Scheme.Modules.pushforward i).obj OC
  let G := (Scheme.Modules.pullback i).obj L
  let T := (Stacks.SheafOfModules.Tensor.sheafTensor X.sheaf).flip.obj L
  letI : T.IsEquivalence :=
    Stacks.RelativeVeryAmple.isEquivalence_tensorRightFunctor_of_isInvertibleModule X L
  have ses := (Stacks.Cohomology.AmpleH1.shortExact_idealSheaf i).map_of_exact T
  have mid : Subsingleton (cohomologyOverField k p (T.obj O) 1) :=
    van_of_iso p (λ_ L).symm v
  have left : Subsingleton (cohomologyOverField k p (T.obj I) (1+1)) :=
    (ModuleCat.isZero_iff_subsingleton).1
      (TopDegreeFiniteness.isZero_cohomologyOverField_of_finiteType_of_topologicalKrullDim_le
        k p (T.obj I) (d := 1) dim (by decide))
  have right : Subsingleton (cohomologyOverField k p (T.obj B) 1) :=
    van_quotient p ses 1 mid left
  let e : T.obj B ≅ (Scheme.Modules.pushforward i).obj G :=
    Stacks.AffineProjectionFormula.closedImmersionProjectionFormulaIso i OC L ≪≫
      (Scheme.Modules.pushforward i).mapIso (λ_ G)
  exact (cohomologyOverFieldPushforwardIsoOfIsClosedImmersion k i p G 1).toLinearEquiv.toEquiv.subsingleton_congr.mpr
    (van_of_iso p e right)

private theorem van_cut (p : X ⟶ Spec (.of k)) [IsProper p]
    (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] (s : L.sections)
    (reg : IsRegularSection X.sheaf.obj X.ringCatSheaf.property s)
    (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M] (N : X.Modules)
    (e : M ⊗ L ≅ N) (q : ℕ)
    (v : Subsingleton (cohomologyOverField k p N q))
    (w : Subsingleton (cohomologyOverField k p M (q+1))) :
    let i := (zeroScheme X L (s.eval (op ⊤))).subschemeι
    Subsingleton (cohomologyOverField k (i ≫ p) ((Scheme.Modules.pullback i).obj N) q) := by
  let i := (zeroScheme X L (s.eval (op ⊤))).subschemeι
  obtain ⟨_,ses⟩ := shortExact_zeroScheme_twist_of_isRegularSection X L s reg M
  have cut := van_quotient p ses q (van_of_iso p e.symm v) w
  apply van_of_iso (i ≫ p) ((Scheme.Modules.pullback i).mapIso e)
  exact (cohomologyOverFieldPushforwardIsoOfIsClosedImmersion k i p
    ((Scheme.Modules.pullback i).obj (M ⊗ L)) q).toLinearEquiv.toEquiv.subsingleton_congr.mpr cut

set_option maxHeartbeats 650000 in
/-- Successive Cartier restrictions. The two ambient twists are allowed
to be arbitrary representatives of the differences N−L and N−2L.
No smoothness or reducedness is required of either member. -/
theorem h1_pair (p : X ⟶ Spec (.of k)) [IsProper p]
    (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] (s : L.sections)
    (reg : IsRegularSection X.sheaf.obj X.ringCatSheaf.property s)
    (N M R : X.Modules) [Stacks.Ample.IsInvertibleModule X M] [Stacks.Ample.IsInvertibleModule X R]
    (e : M ⊗ L ≅ N) (b : R ⊗ L ≅ M)
    (vn : Subsingleton (cohomologyOverField k p N 1))
    (vm : Subsingleton (cohomologyOverField k p M 2))
    (vr : Subsingleton (cohomologyOverField k p R 3)) :
    let D := zeroScheme X L (s.eval (op ⊤))
    let i := D.subschemeι
    let G := (Scheme.Modules.pullback i).obj L
    letI := isInvertible_pullbackObj i L
    ∀ t : G.sections, IsRegularSection D.subscheme.sheaf.obj D.subscheme.ringCatSheaf.property t →
      let j := (zeroScheme D.subscheme G (t.eval (op ⊤))).subschemeι
      Subsingleton (cohomologyOverField k (j ≫ i ≫ p) ((Scheme.Modules.pullback (j ≫ i)).obj N) 1) := by
  intro D i G
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i L
  intro t h
  let j := (zeroScheme D.subscheme G (t.eval (op ⊤))).subschemeι
  let F := (Scheme.Modules.pullback i).obj M
  let B := (Scheme.Modules.pullback i).obj N
  letI : Stacks.Ample.IsInvertibleModule D.subscheme F := isInvertible_pullbackObj i M
  have en : F ⊗ G ≅ B :=
    (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso i M L).symm ≪≫
      (Scheme.Modules.pullback i).mapIso e
  have vB := van_cut p L s reg M N e 1 vn vm
  have vF := van_cut p L s reg R M b 2 vm vr
  have v := van_cut (i ≫ p) G t h F B en 1 vB vF
  exact van_of_iso (j ≫ i ≫ p) ((Scheme.Modules.pullbackComp j i).app N) v

end FanoThreefolds.PanelE.GenusBound.Movable
