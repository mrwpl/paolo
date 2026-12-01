import Negativity.FiniteMapDegreeSemanticResidueComp
import Negativity.AffineFiberPrimeBridge

/-! Inertia degree on an affine finite-map chart equals the genuine
residue degree of the corresponding scheme morphism at a closed target
point. The proof uses naturality of evaluation and maximality of the
target prime. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem finiteMap_affine_inertiaDeg_eq_residueDegree
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    (U : Y.Opens) (hU : IsAffineOpen U)
    (hV : IsAffineOpen (f ⁻¹ᵁ U))
    (x : f ⁻¹ᵁ U)
    [hpmax : ((hU.primeIdealOf ⟨f x.1, x.2⟩).asIdeal).IsMaximal] :
    let R := Γ(Y, U)
    let S := Γ(X, f ⁻¹ᵁ U)
    letI : Algebra R S := (f.app U).hom.toAlgebra
    (hV.primeIdealOf x).asIdeal.inertiaDeg R =
      f.residueDegree x.1 := by
  let V := f ⁻¹ᵁ U
  let y : U := ⟨f x.1, x.2⟩
  let R := Γ(Y, U)
  let S := Γ(X, V)
  let p : Ideal R := (hU.primeIdealOf y).asIdeal
  let q : Ideal S := (hV.primeIdealOf x).asIdeal
  letI : Algebra R S := (f.app U).hom.toAlgebra
  letI : q.LiesOver p := by
    constructor
    have h := (affineChart_under_eq_iff_fiber f U hU V hV le_rfl x y).mpr rfl
    rw [Scheme.Hom.appLE_eq_app] at h
    simpa only [Ideal.under_def, RingHom.algebraMap_toAlgebra] using h.symm
  letI := Localization.AtPrime.algebraOfLiesOver p q
  letI : Algebra R (Y.residueField y.1) :=
    (Y.evaluation U y.1 y.2).hom.toAlgebra
  letI : Algebra S (X.residueField x.1) :=
    (X.evaluation V x.1 x.2).hom.toAlgebra
  letI : Algebra (Y.residueField y.1) (X.residueField x.1) :=
    (f.residueFieldMap x.1).hom.toAlgebra
  let Ep := affineOpen_residueFieldAlgEquiv Y U hU y
  let Eq := affineOpen_residueFieldAlgEquiv X V hV x
  change q.inertiaDeg R = f.residueDegree x.1
  rw [Ideal.inertiaDeg_eq p]
  refine Algebra.finrank_eq_of_equiv_equiv Ep.toRingEquiv Eq.toRingEquiv ?_
  apply RingHom.ext
  intro a
  obtain ⟨r, rfl⟩ := p.algebraMap_residueField_surjective a
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe]
  rw [← IsScalarTower.algebraMap_apply R p.ResidueField q.ResidueField r]
  change (f.residueFieldMap x.1)
    (Ep (algebraMap R p.ResidueField r)) =
    Eq (algebraMap R q.ResidueField r)
  rw [Ep.commutes]
  have hq : algebraMap R q.ResidueField r =
      algebraMap S q.ResidueField ((f.app U).hom r) := by
    exact (IsScalarTower.algebraMap_apply R S q.ResidueField r).symm
  rw [hq, Eq.commutes]
  simpa only [RingHom.algebraMap_toAlgebra] using
    (Scheme.evaluation_naturality_apply f x.1 x.2 r)

end Negativity
