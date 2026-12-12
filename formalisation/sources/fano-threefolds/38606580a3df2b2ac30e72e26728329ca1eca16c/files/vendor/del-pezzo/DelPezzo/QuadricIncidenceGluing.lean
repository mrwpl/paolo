import DelPezzo.QuadricMarkedCharts
import DelPezzo.QuadricGenericPoint
import DelPezzo.QuadricAtlasGlue
import DelPezzo.QuadricBlowupBirational
import DelPezzo.MinimalDelPezzoProduct

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
namespace DelPezzo.QuadricMarked
noncomputable section
variable (k : Type u) [Field k] [IsAlgClosed k]

/-- Over the complement of the centre, the universal property makes a lift unique. -/
private theorem lift_ext_off {X T : Scheme.{u}} (I : X.IdealSheafData) (f : T ⟶ X)
    (away : ∀ t, f t ∉ I.support) (a b : T ⟶ blowUp I)
    (ha : a ≫ blowUpToBase I = f) (hb : b ≫ blowUpToBase I = f) : a = b := by
  have h : Stacks.Blowup.IsCartierOver I (Over.mk f) := by
    change Stacks.Divisors.IsEffectiveCartierDivisor (I.comap f)
    rw [QuadricPlane.comap_eq_top_of_avoids I f away]
    exact Stacks.Divisors.isEffectiveCartierDivisor_top
  exact (blowUpLift_unique I f h a ha).trans (blowUpLift_unique I f h b hb).symm

private theorem last_avoids (a : QuadricProduct.plane k) : π k (sourceChart k 4 a) ∉ (centreIdeal k).support := by
  intro h
  change (away k 1 1 (by decide) ≫ π k) a ∈ ((centreIdeal k).support : Set _) at h
  rw [away_toBase, centreIdeal, quadricPointIdeal, Scheme.IdealSheafData.coe_support_vanishingIdeal] at h
  have he : QuadricProduct.chart k 1 1 a = QuadricProduct.markedPoint k := h
  exact (by decide : ¬ ((1 : Fin 2) = 0 ∧ (1 : Fin 2) = 0))
    ((QuadricProduct.markedPoint_mem_chart k 1 1).mp ⟨a, he⟩)

private theorem centre_ne_bot : centreIdeal k ≠ ⊥ := by
  intro h
  apply last_avoids k (QuadricPlane.origin k)
  have hs : (centreIdeal k).support = ⊤ := (congrArg Scheme.IdealSheafData.support h).trans
    Scheme.IdealSheafData.support_bot
  rw [hs]
  trivial

private theorem quadric_integral : IsIntegral (QuadricProduct.quadric k) :=
  (projectiveLineProduct_surface k).1.toIsVariety.toIsIntegral

private theorem quadric_separated : (QuadricProduct.quadric k).IsSeparated := by
  let l := projToSpecCoeff k 1
  let s := pullback.fst l l ≫ l
  letI : IsSeparated s := (projectiveLineProduct_surface k).1.toIsVariety.toIsSeparated
  refine ⟨?_⟩
  rw [← terminal.comp_from s]
  infer_instance

private theorem plane_separated : (AlgebraicGeometry.Proj (polyGrading k 2)).IsSeparated := by
  let s := projToSpecCoeff k 2
  letI : IsProper s := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 2
  refine ⟨?_⟩
  rw [← terminal.comp_from s]
  infer_instance

private abbrev a (i : Fin 5) := QuadricGeneric.test k i ≫ sourceChart k i
private abbrev b (i : Fin 5) := QuadricGeneric.test k i ≫ targetChart k i

private theorem commonSource (i : Fin 5) : a k i = a k 4 := by
  apply lift_ext_off (centreIdeal k) (a k 4 ≫ π k) (fun t => last_avoids k (QuadricGeneric.test k 4 t))
  · apply pullback.hom_ext
    · simp only [a, Category.assoc, sourceChart_fst, QuadricGeneric.test_xMap]
    · simp only [a, Category.assoc, sourceChart_snd, QuadricGeneric.test_yMap]
  · rfl

private theorem commonTarget (i : Fin 5) : b k i = b k 4 := by
  apply lift_ext_off (QuadricPlane.ideal k) (b k 4 ≫ QuadricPlane.toPlane k)
    (fun t => QuadricPlane.toPlane_chartC_avoids k (QuadricGeneric.test k 4 t))
  · simp only [b, Category.assoc, targetChart_toPlane, QuadricGeneric.test_planeMap]
  · rfl

private theorem dominantTest (i : Fin 5) : IsDominant (QuadricGeneric.test k i) := by
  letI : IsIntegral (QuadricProduct.quadric k) := quadric_integral k
  letI : IsIntegral (Z k) := isIntegral_blowUp (centreIdeal k) (centre_ne_bot k)
  letI : IsDominant (sourceChart k 4) :=
    ⟨(sourceChart k 4).isOpenEmbedding.isOpen_range.dense
      ⟨_, QuadricPlane.origin k, rfl⟩⟩
  letI : IsDominant (QuadricGeneric.test k 4) := QuadricGeneric.test_last_dominant k
  letI : IsDominant (QuadricGeneric.test k i ≫ sourceChart k i) :=
    by change IsDominant (a k i); rw [commonSource k i]; infer_instance
  exact IsDominant.of_comp_of_isOpenImmersion (QuadricGeneric.test k i) (sourceChart k i)

/-- The five marked affine charts determine an actual isomorphism of the two incidence models. -/
theorem exists_markedIso : ∃ e : Z k ≅ QuadricPlane.W k,
    ∀ i, sourceChart k i ≫ e.hom = targetChart k i := by
  letI := quadric_separated k
  letI := plane_separated k
  letI : (Z k).IsSeparated := isSeparated_blowUp_of_isSeparated (centreIdeal k)
  letI : (QuadricPlane.W k).IsSeparated := isSeparated_blowUp_of_isSeparated (QuadricPlane.ideal k)
  letI (i : Fin 5) : IsDominant (QuadricGeneric.test k i) := dominantTest k i
  exact QuadricAtlas.exists_iso_of_common_dense_chart_points (sourceChart k) (targetChart k)
    (sourceChart_cover k) (targetChart_cover k) (QuadricGeneric.test k)
    (fun i j => (commonSource k i).trans (commonSource k j).symm)
    (fun i j => (commonTarget k i).trans (commonTarget k j).symm)

end
end DelPezzo.QuadricMarked
