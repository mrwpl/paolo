import FanoThreefolds.PanelEPointProjAtlasGlobalRings

noncomputable section

open AlgebraicGeometry CategoryTheory TensorProduct
open scoped TensorProduct
open FanoThreefolds.PanelE.PointProjAtlas

namespace FanoThreefolds.PanelE

universe u v w z

abbrev smallAmpleGroundAlg (k K B : Type*) [Field k] [Field K] [CommRing B]
    [Algebra k K] [Algebra K B] : Algebra k B := ((algebraMap K B).comp (algebraMap k K)).toAlgebra

theorem smallAmple_chartTowers {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]
    {R : Type w} {S : Type z} [CommRing R] [CommRing S] [p : Algebra k R] [q : Algebra K S]
    (e : CoefficientChange.RingComparison p q) :
    letI := smallAmpleGroundAlg k K S
    letI := (CoefficientChange.ringMap e).toAlgebra
    IsScalarTower k K S ∧ IsScalarTower k R S := by
  letI := smallAmpleGroundAlg k K S
  letI := (CoefficientChange.ringMap e).toAlgebra
  letI : IsScalarTower k K S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let β := (e.toAlgHom.restrictScalars k).comp (Algebra.TensorProduct.includeRight : R →ₐ[k] K ⊗[k] R)
  letI : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq fun a => (β.commutes a).symm
  exact ⟨inferInstance,inferInstance⟩

theorem smallAmple_chartPushout {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]
    {R : Type w} {S : Type z} [CommRing R] [CommRing S] [p : Algebra k R] [q : Algebra K S]
    (e : CoefficientChange.RingComparison p q) :
    letI := smallAmpleGroundAlg k K S
    letI := (CoefficientChange.ringMap e).toAlgebra
    letI := (smallAmple_chartTowers e).1
    letI := (smallAmple_chartTowers e).2
    Algebra.IsPushout k K R S := by
  letI := smallAmpleGroundAlg k K S
  letI := (CoefficientChange.ringMap e).toAlgebra
  letI := (smallAmple_chartTowers e).1
  letI := (smallAmple_chartTowers e).2
  exact ⟨IsBaseChange.of_equiv e.toLinearEquiv (fun _ => rfl)⟩

private theorem smallAmple_dualChange {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module.FinitePresentation R M] [Module.Flat R S]
    [AddCommGroup N] [Module S N] (f : S ⊗[R] M ≃ₗ[S] N) :
    ∃ E : S ⊗[R] Module.Dual R M ≃ₗ[S] Module.Dual S N, ∀ l, E (1 ⊗ₜ[R] l) = extendFunctional f l := by
  let h := Module.FinitePresentation.isBaseChange_map R M R S
  let g := AlgebraTensorModule.rid R S S
  refine ⟨h.equiv.trans (f.arrowCongr g),fun l => functional_ext_of_one f _ _ (fun w => ?_)⟩
  rw [extendFunctional_one,LinearEquiv.trans_apply,h.equiv_tmul,one_smul,
    LinearEquiv.arrowCongr_apply,f.symm_apply_apply]
  change AlgebraTensorModule.rid R S S
    ((LinearMap.baseChange S (l : M →ₗ[R] R)) ((1 : S) ⊗ₜ[R] w)) = algebraMap R S (l w)
  rw [LinearMap.baseChange_tmul,AlgebraTensorModule.rid_tmul] <;> simp [Algebra.smul_def]

/-- A change between finite-type projective charts is linear over the upper
coordinate ring on the actual anticanonical sections. Its scalar-one values are
exactly the marked field comparison used by the finite-cover equalizer. -/
theorem smallAmple_anticanonicalRingChange {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} {Y : Scheme.{v}} (s : X ⟶ Spec (.of k)) (t : Y ⟶ Spec (.of K))
    {U : X.Opens} {V : Y.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (ft : (openCoeffHom s U).hom.FiniteType) (e : openRingChange s t U V) :
    letI := (CoefficientChange.ringMap e).toAlgebra
    ∃ D : Γ(Y,V) ⊗[Γ(X,U)] Γ(sheafDual (canonicalBundle s),U) ≃ₗ[Γ(Y,V)] Γ(sheafDual (canonicalBundle t),V),
      ∀ x : Γ(sheafDual (canonicalBundle s),U), D (1 ⊗ₜ[Γ(X,U)] x) =
        localChange s t hU hV ft e (1 ⊗ₜ[k] (x : PointCover.Sec s (sheafDual (canonicalBundle s)) U)) := by
  let R : Type u := Γ(X,U)
  let S : Type v := Γ(Y,V)
  letI : Algebra k R := (openCoeffHom s U).hom.toAlgebra
  letI : Algebra K S := (openCoeffHom t V).hom.toAlgebra
  letI : Algebra k S := smallAmpleGroundAlg k K S
  letI : Algebra R S := (CoefficientChange.ringMap e).toAlgebra
  letI : IsScalarTower k K S := (smallAmple_chartTowers e).1
  letI : IsScalarTower k R S := (smallAmple_chartTowers e).2
  letI : Algebra.IsPushout k K R S := smallAmple_chartPushout e
  letI : Algebra.IsPushout k R K S := .symm (smallAmple_chartPushout e)
  letI : Algebra.FiniteType k R := ft
  letI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  let W := ↥(⋀[R]^3 Ω[R⁄k])
  letI : Module.FinitePresentation R W := Module.finitePresentation_of_finite R W
  letI : Module.Flat R S := Module.Flat.of_linearEquiv (Algebra.IsPushout.equiv k R K S).symm.toLinearEquiv
  let f := PointCover.affineThreeFormsBaseChange k K R S
  obtain ⟨D,hD⟩ := smallAmple_dualChange f
  let E := ((actualDualCoordinates s U hU).baseChange R S _ _).trans
    (D.trans (actualDualCoordinates t V hV).symm)
  refine ⟨E,fun x => ?_⟩
  apply (actualDualCoordinates t V hV).injective
  let a : PointCover.Sec s (sheafDual (canonicalBundle s)) U := x
  let y : PointCover.Sec t (sheafDual (canonicalBundle t)) V := localChange s t hU hV ft e (1 ⊗ₜ[k] a)
  let y₀ : Γ(sheafDual (canonicalBundle t),V) := y
  have lowerFrame : fieldDualChart s U hU a = actualDualCoordinates s U hU x := rfl
  have upperFrame : fieldDualChart t V hV y = actualDualCoordinates t V hV y₀ := rfl
  have extended (l : CoefficientChange.DualThree k R) :
      CoefficientChange.onDual e l = extendFunctional f l := rfl
  have ringValue : actualDualCoordinates t V hV (E ((1 : S) ⊗ₜ[R] x)) =
      extendFunctional f (actualDualCoordinates s U hU x) := by
    let b := (actualDualCoordinates s U hU).baseChange R S _ _
    let u := actualDualCoordinates t V hV
    let q : S ⊗[R] Γ(sheafDual (canonicalBundle s),U) := (1 : S) ⊗ₜ[R] x
    let l : CoefficientChange.DualThree k R := actualDualCoordinates s U hU x
    have eval : E q = u.symm (D (b q)) := rfl
    have pure : b q = (1 : S) ⊗ₜ[R] l := rfl
    have cancel : u (E q) = D (b q) :=
      (congrArg (fun z : Γ(sheafDual (canonicalBundle t),V) => u z) eval).trans (u.apply_symm_apply _)
    have tensor : D (b q) = D ((1 : S) ⊗ₜ[R] l) :=
      congrArg (fun z : S ⊗[R] CoefficientChange.DualThree k R => D z) pure
    exact cancel.trans (tensor.trans (hD l))
  have lowerValue : extendFunctional f (actualDualCoordinates s U hU x) =
      CoefficientChange.onDual e (fieldDualChart s U hU a) :=
    ((congrArg (CoefficientChange.onDual e) lowerFrame).trans (extended _)).symm
  have fieldValue : CoefficientChange.onDual e (fieldDualChart s U hU a) = fieldDualChart t V hV y :=
    (localChange_one s t hU hV ft e a).symm
  change actualDualCoordinates t V hV (E ((1 : S) ⊗ₜ[R] x)) = actualDualCoordinates t V hV y₀
  exact ringValue.trans (lowerValue.trans (fieldValue.trans upperFrame))

end FanoThreefolds.PanelE
