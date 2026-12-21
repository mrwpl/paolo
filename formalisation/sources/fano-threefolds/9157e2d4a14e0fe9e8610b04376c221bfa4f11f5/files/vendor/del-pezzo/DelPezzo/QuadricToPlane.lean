import DelPezzo.QuadricIncidenceGluing
import DelPezzo.QuadricRulingTransport
import DelPezzo.QuadricRulingBoundary
import DelPezzo.QuadricOrdinaryBlowup

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
namespace DelPezzo
open QuadricMarked

noncomputable section
variable (k : Type u) [Field k] [IsAlgClosed k]

/-- The incidence isomorphism at the marked point has the two labelled ruling transforms as
its fibres over the ordinary plane centres. -/
theorem quadricToPlaneAt_markedPoint :
    QuadricToPlaneAt k (QuadricProduct.markedPoint k) (QuadricProduct.markedPoint_closed k) := by
  obtain ⟨e, he⟩ := exists_markedIso k
  let φ := e.hom ≫ QuadricPlane.toPlane k
  let l := projToSpecCoeff k 1
  let f := pullback.fst l l
  let g := pullback.snd l l
  have hφ (i : Fin 5) : sourceChart k i ≫ φ = QuadricMarkedCoordinates.planeMap k i := by
    change sourceChart k i ≫ e.hom ≫ _ = _
    rw [← Category.assoc, he, targetChart_toPlane]
  have hb : MMP.Mori.IsBirationalMorphism φ := isBirationalMorphism_iso_hom_comp e _
    (isBirationalMorphism_blowUpToBase_of_ne_bot (QuadricPlane.ideal k) (QuadricPlane.ideal_ne_bot k))
  obtain ⟨h₀,h₁⟩ := QuadricRulingBoundary.labelled_fibres_of_chart_tuples k (π k) f g φ
    (QuadricProduct.markedPoint k) (QuadricProduct.eq_closedPoint_iff_coordinates k _
      (QuadricProduct.markedPoint_closed k)) (QuadricProduct.markedPoint_fst k)
    (QuadricProduct.markedPoint_snd k) (sourceChart k) (sourceChart_cover k)
    (sourceChart_fst k) (sourceChart_snd k) hφ
  refine ⟨φ, ?_, hb, QuadricPlane.centre k 0, QuadricPlane.centre k 1,
    QuadricPlane.centre_closed k 0, QuadricPlane.centre_closed k 1, QuadricPlane.centres_ne k,
    h₀, h₁, e, rfl⟩
  let C : (Z k).OpenCover.{0} :=
    { I₀ := Fin 5, X := fun _ => QuadricProduct.plane k, f := sourceChart k,
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        exact ⟨sourceChart_cover k, fun _ => inferInstance⟩ }
  apply C.hom_ext
  intro i
  change sourceChart k i ≫ φ ≫ projToSpecCoeff k 2 = sourceChart k i ≫ π k ≫ f ≫ l
  rw [← Category.assoc, hφ, ← Category.assoc (π k), ← Category.assoc,
    show sourceChart k i ≫ π k ≫ f = QuadricMarkedCoordinates.xMap k i from sourceChart_fst k i]
  exact (QuadricCoordinates.point_toBase k _ _ _).trans (QuadricCoordinates.point_toBase k _ _ _).symm

/-- Book Lemma 2.13, for every closed point and over the original coefficient field. -/
theorem quadricToPlaneStatement_proved : QuadricToPlaneStatement.{u} := by
  intro k _ _ _ p hp
  exact quadricToPlaneAt_of_closedPoint k p (QuadricProduct.markedPoint k) hp
    (QuadricProduct.markedPoint_closed k) (quadricToPlaneAt_markedPoint k)

end
end DelPezzo
