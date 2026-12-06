import FanoThreefolds.PanelBRestartConstructionSlice
import Mathlib.RingTheory.Ideal.Quotient.Operations

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
namespace FanoThreefolds.PanelB.Pentagon.GlobalSlice
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
variable (k : Type u) [Field k] [CharZero k]

private theorem dehom_castSucc (i : Fin 3) :
    dehomCoeff k (3 : Fin 4) (X i.castSucc) = X i := by
  rw [show (3 : Fin 4) = Fin.last 3 by decide]
  simpa only [Fin.succAbove_last] using dehomCoeff_X_succAbove k (Fin.last 3) i

theorem dehom_rows (i : Fin 5) :
    dehomCoeff k (3 : Fin 4) (rows k i).val = solvedVariables k i := by
  have a : dehomCoeff k (3 : Fin 4) (X 0) = X 0 := dehom_castSucc k 0
  have b : dehomCoeff k (3 : Fin 4) (X 1) = X 1 := dehom_castSucc k 1
  have c : dehomCoeff k (3 : Fin 4) (X 2) = X 2 := dehom_castSucc k 2
  have t := dehomCoeff_X_self k (3 : Fin 4)
  fin_cases i <;> simp [rows,coord,solvedVariables,a,b,c,t,nsmul_eq_mul,neg_mul,map_ofNat]

theorem dehom_quadric (i : Fin 5) :
    dehomCoeff k (3 : Fin 4) (quadric k i).val = solvedEquation k i := by
  change dehomCoeff k 3 ((rows k i).val * (rows k (i+2)).val) = _
  rw [map_mul,dehom_rows,dehom_rows]
  rfl

/-- The literal ideal sheaf presents the full affine scheme by the five
dehomogenized quadratic equations, with their scheme multiplicities. -/
theorem chart_kernel :
    RingHom.ker (chartPresentation (sliceIdeal k).subschemeι (3 : Fin 4)) = solvedIdeal k := by
  let U : (AlgebraicGeometry.Proj (polyGrading k 3)).affineOpens :=
    ⟨Proj.basicOpen (polyGrading k 3) (X 3),isAffineOpen_basicOpen_X (R := k) (3 : Fin 4)⟩
  let e := sectionsChartEquiv k (3 : Fin 4)
  have single (i : Fin 5) :
      (equationIdeal k i).ideal U = Ideal.span {e (solvedEquation k i)} := by
    rw [← Scheme.IdealSheafData.ker_subschemeι (equationIdeal k i),Scheme.Hom.ker_apply]
    have h := ker_app_basicOpen_X_of_ker_eq_zeroScheme k (quadric k i)
      (equationIdeal k i).subschemeι (Scheme.IdealSheafData.ker_subschemeι _) (3 : Fin 4)
    simpa only [dehom_quadric] using h
  have J : RingHom.ker ((sliceIdeal k).subschemeι.app U.1).hom =
      (solvedIdeal k).map e.toRingHom := by
    rw [← Scheme.Hom.ker_apply,Scheme.IdealSheafData.ker_subschemeι]
    rw [sliceIdeal,Scheme.IdealSheafData.ideal_iSup,iSup_apply,solvedIdeal,
      Ideal.span_range_eq_iSup,Ideal.map_iSup]
    congr 1
    funext i
    rw [Ideal.map_span,Set.image_singleton]
    exact single i
  change (RingHom.ker ((sliceIdeal k).subschemeι.app U.1).hom).comap e.toRingHom = solvedIdeal k
  rw [J]
  exact Ideal.comap_map_of_bijective e.toRingHom e.bijective

def chartRingEquiv : SolvedAlgebra k ≃+*
    Γ((sliceIdeal k).subscheme,subschemeChart (sliceIdeal k).subschemeι (3 : Fin 4)) :=
  (Ideal.quotEquivOfEq (chart_kernel k).symm).trans
    (RingHom.quotientKerEquivOfSurjective (chartPresentation_surjective _ 3))

theorem chartRingEquiv_scalar (a : k) :
    chartRingEquiv k (algebraMap k (SolvedAlgebra k) a) =
      (((sliceIdeal k).subschemeι ≫ projToSpecCoeff k 3).appLE ⊤
        (subschemeChart (sliceIdeal k).subschemeι (3 : Fin 4)) le_top).hom
          ((Scheme.ΓSpecIso (.of k)).inv.hom a) :=
  chartPresentation_C (sliceIdeal k).subschemeι 3 a

/-- The complete central pentagon slice is five ordinary points over the original
field. The triangle specifies the coefficient algebra of the isomorphism. -/
theorem split_over :
    ∃ e : (sliceIdeal k).subscheme ≅ Spec (.of (Fin 5 → k)),
      e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k (Fin 5 → k))) =
        (sliceIdeal k).subschemeι ≫ projToSpecCoeff k 3 := by
  let Z := (sliceIdeal k).subscheme
  let i := (sliceIdeal k).subschemeι
  let s := i ≫ projToSpecCoeff k 3
  let U := subschemeChart i (3 : Fin 4)
  have hU : U = ⊤ := lastChart_top k
  have hA : IsAffineOpen U := isAffineOpen_subschemeChart i 3
  rw [hU] at hA
  letI : IsAffine ((⊤ : Z.Opens).toScheme) := hA
  letI : IsAffine Z := IsAffine.of_isIso Z.topIso.inv
  have chart : ∃ E : (Fin 5 → k) ≃+* Γ(Z,U),
      ∀ a : k, E (algebraMap k (Fin 5 → k) a) =
        (s.appLE ⊤ U le_top).hom ((Scheme.ΓSpecIso (.of k)).inv.hom a) := by
    refine ⟨(solvedSplit k).symm.toRingEquiv.trans (chartRingEquiv k), fun a => ?_⟩
    change chartRingEquiv k ((solvedSplit k).symm (algebraMap k (Fin 5 → k) a)) = _
    rw [AlgEquiv.commutes]
    exact chartRingEquiv_scalar k a
  rw [hU] at chart
  obtain ⟨E,comp⟩ := chart
  let c := CommRingCat.ofHom (algebraMap k (Fin 5 → k))
  let e := E.toCommRingCatIso
  have triangle : c ≫ e.hom = (Scheme.ΓSpecIso (.of k)).inv ≫ s.appTop := by
    ext a
    change E (algebraMap k (Fin 5 → k) a) = s.appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom a)
    have top : s.appLE ⊤ ⊤ le_top = s.appTop := s.appLE_eq_app
    exact (comp a).trans (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom top) _)
  refine ⟨Z.isoSpec ≪≫ Scheme.Spec.mapIso e.op, ?_⟩
  change (Z.toSpecΓ ≫ Spec.map e.hom) ≫ Spec.map c = s
  rw [Category.assoc,← Spec.map_comp,triangle,Spec.map_comp,← Category.assoc,
    ← Scheme.toSpecΓ_naturality,Category.assoc,toSpecΓ_SpecMap_ΓSpecIso_inv,Category.comp_id]

end
end FanoThreefolds.PanelB.Pentagon.GlobalSlice
