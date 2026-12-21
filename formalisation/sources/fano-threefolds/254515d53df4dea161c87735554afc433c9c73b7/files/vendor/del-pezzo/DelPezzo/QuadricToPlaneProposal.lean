import MMP.AlgebraicGeometry.Morphisms.Birational.RationalMap
import StacksFrontier.AlgebraicGeometry.Blowup.PointBlowupOpenCover
import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Comparison
import Mathlib.FieldTheory.IsAlgClosed.Basic

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u

namespace DelPezzo

/-- The reduced closed point used as the centre of the quadric blowup. -/
noncomputable def quadricPointIdeal {X : Scheme.{u}} (p : X) (hp : IsClosed ({p} : Set X)) :
    X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal ⟨{p}, hp⟩

/-- The reduced union of the two ordinary centres on the plane. -/
noncomputable def quadricPairIdeal {Y : Scheme.{u}} (a b : Y)
    (ha : IsClosed ({a} : Set Y)) (hb : IsClosed ({b} : Set Y)) : Y.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨({a} : Set Y) ∪ {b}, ha.union hb⟩

/-- Carrier of the strict transform of the ruling fibre through p. -/
def quadricRulingTransform {Z Q L : Scheme.{u}} (π : Z ⟶ Q) (f : Q ⟶ L) (p : Q) :
    Set Z := closure (π ⁻¹' ((f ⁻¹' {f p}) \ {p}))

/-- A marked quadric point blowup with its plane morphism and the two labelled fibres. -/
def QuadricToPlaneAt (k : Type u) [Field k]
    (p : (pullback (projToSpecCoeff k 1) (projToSpecCoeff k 1) : Scheme.{u}))
    (hp : IsClosed ({p} : Set _)) : Prop :=
  let l := projToSpecCoeff k 1
  let π := blowUpToBase (quadricPointIdeal p hp)
  ∃ (φ : blowUp (quadricPointIdeal p hp) ⟶ AlgebraicGeometry.Proj (polyGrading k 2)),
    φ ≫ projToSpecCoeff k 2 = π ≫ pullback.fst l l ≫ l ∧
    MMP.Mori.IsBirationalMorphism φ ∧
    ∃ (a b : AlgebraicGeometry.Proj (polyGrading k 2))
      (ha : IsClosed ({a} : Set _)) (hb : IsClosed ({b} : Set _)),
      a ≠ b ∧
      φ ⁻¹' {a} = quadricRulingTransform π (pullback.fst l l) p ∧
      φ ⁻¹' {b} = quadricRulingTransform π (pullback.snd l l) p ∧
      ∃ e : blowUp (quadricPointIdeal p hp) ≅ blowUp (quadricPairIdeal a b ha hb),
        e.hom ≫ blowUpToBase (quadricPairIdeal a b ha hb) = φ

/-- Book Lemma 2.13 for every closed point of the split quadric over the given field. -/
def QuadricToPlaneStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (p : (pullback (projToSpecCoeff k 1) (projToSpecCoeff k 1) : Scheme.{u}))
    (hp : IsClosed ({p} : Set _)), QuadricToPlaneAt k p hp

end DelPezzo
