import RationalCurves.JetAlgebra.CoherentDegree
import MiyaokaMori.AlgebraicGeometry.Modules.FiltrationLineQuotients
import MiyaokaMori.AlgebraicGeometry.Divisors.Degree.DegreeAdditiveFiltration
import MiyaokaMori.AlgebraicGeometry.Cohomology.Coherent.SheafCohomologyFiniteTwoOutOfThree

/-! The coherent degree agrees with the determinant degree already used for
the jet bundles. The comparison uses actual saturated line filtrations of
vector bundles on the smooth curve, as in the manuscript. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {K : Type u} [Field K] (C : SmoothProjectiveCurve K)

theorem coherentDegree_zero_of_isZero (F : C.toScheme.Modules) [F.IsCoherent]
    (hF : IsZero F) : coherentDegree C F = 0 := by
  rw [coherentDegree_rank_zero C F (coherentRank_zero_of_isZero F hF),
    sheafEulerCharacteristic_eq_sum C.toScheme C.isProper F]
  apply Finset.sum_eq_zero
  intro n _
  have := sheafCohomology.subsingleton_of_isZero F hF n
  simp only [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]

theorem vector_isZero_of_rank_zero (E : VectorBundle C.toVariety) (hE : E.rank = 0) :
    IsZero E.toModules := by
  have : E.toModules.IsLocallyFree := E.locallyFree
  have : E.toModules.IsFiniteType := E.isFiniteType
  apply MiyaokaMori.CoherentDevissage.isZero_of_forall_subsingleton_stalk
  intro x
  obtain ⟨b⟩ := MiyaokaMori.ModulesStalkCriteria.exists_stalk_basis_fin E.toModules 0
    (fun y => (E.rankAtStalk_eq y).trans hE) x
  exact b.equivFun.toEquiv.subsingleton_congr.mpr inferInstance

private theorem determinant_degree_zero (E : VectorBundle C.toVariety) (hE : E.rank = 0) :
    VectorBundle.degree E = 0 := by
  obtain ⟨F⟩ := exists_subbundleFiltration E
  rw [degree_eq_sum_lineQuotient_degrees E F]
  have : IsEmpty (Fin E.rank) := by rw [hE]; infer_instance
  exact Finset.sum_eq_zero fun i _ => isEmptyElim i

theorem coherentDegree_vector (E : VectorBundle C.toVariety) :
    coherentDegree C E.toModules = VectorBundle.degree E := by
  obtain ⟨F⟩ := exists_subbundleFiltration E
  have hstep (i : Fin E.rank) :
      coherentDegree C (F.sub i.succ).toModules =
        coherentDegree C (F.sub i.castSucc).toModules + LineBundle.degree (F.lineQuotient i) ∧
      VectorBundle.degree (F.sub i.succ) =
        VectorBundle.degree (F.sub i.castSucc) + LineBundle.degree (F.lineQuotient i) := by
    let S : ShortComplex C.toScheme.Modules :=
      ShortComplex.mk (F.incl i) (cokernel.π (F.incl i)) (cokernel.condition _)
    let := F.mono i
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel (F.incl i) }
    obtain ⟨q⟩ := F.quotient_iso i
    have : (cokernel (F.incl i)).IsCoherent :=
      MiyaokaMori.CoherentDevissage.isCoherent_cokernel (F.incl i)
    constructor
    · have h := coherentDegree_add C S hS
      change coherentDegree C (F.sub i.succ).toModules =
        coherentDegree C (F.sub i.castSucc).toModules +
          coherentDegree C (cokernel (F.incl i)) at h
      rw [coherentDegree_iso C q, coherentDegree_line] at h
      exact h
    · have h := VectorBundle.degree_add_of_shortExact hS
        (F.sub i.castSucc) (F.sub i.succ) (F.lineQuotient i).toVectorBundle
        (Iso.refl _) (Iso.refl _) q.symm
      simpa only [lineBundle_vector_degree] using h
  have hsub (j : Fin (E.rank + 1)) :
      coherentDegree C (F.sub j).toModules = VectorBundle.degree (F.sub j) := by
    induction j using Fin.induction with
    | zero =>
      have h0 : (F.sub 0).rank = 0 := F.rank_eq 0
      rw [coherentDegree_zero_of_isZero C _ (vector_isZero_of_rank_zero C _ h0),
        determinant_degree_zero C _ h0]
    | succ i ih => rw [(hstep i).1, (hstep i).2, ih]
  have hlast : VectorBundle.degree (F.sub (Fin.last E.rank)) = VectorBundle.degree E := by
    rw [VectorBundle.degree_eq_lineBundle_degree_det,
      VectorBundle.degree_eq_lineBundle_degree_det]
    apply LineBundle.degree_congr
    dsimp only [VectorBundle.det]
    exact moduleExteriorIso C.toScheme (F.sub (Fin.last E.rank)).rank F.lastIso ≪≫
      eqToIso (by rw [F.rank_eq]; simp)
  exact (coherentDegree_iso C F.lastIso).symm.trans ((hsub _).trans hlast)

end
end RationalCurves.JetAlgebra
