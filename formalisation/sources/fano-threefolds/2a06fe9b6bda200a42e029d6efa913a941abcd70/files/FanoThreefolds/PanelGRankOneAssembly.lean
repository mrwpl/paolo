import FanoThreefolds.PanelGRankOneTarget
import FanoThreefolds.PanelGIndexBoundProof
import FanoThreefolds.PanelGProjectiveSpaceProof
import FanoThreefolds.PanelGQuadricProof

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)

universe u

namespace FanoThreefolds.PanelG

/-- The bounded greatest divisor is exactly the coefficient of the anticanonical
class on the ample integral generator. -/
theorem rankOneReductionStatement_proved : RankOneReductionStatement.{u} := by
  refine fun k _ _ _ X s _ _ dim ample rho => ?_
  let A := sheafDual (canonicalBundle s)
  letI invA : Stacks.Ample.IsInvertibleModule X A := threefoldAnticanonicalInvertible s dim
  let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA
  obtain ⟨H, h, ampleH, gen, n, pos, power⟩ :=
    PanelB.DegreeBound.rankOneFanoPrimitiveGeneratorStatement_proved k X s dim ample rho
  letI := h.toAlgebraicGeometry
  obtain ⟨r, greatest, lower, upper⟩ :=
    generalIndexBoundPackage_proved.2 k X s dim a ample rho
  have coeff := (tensorPowerIso_iff_picardClass_eq_zsmul A H a h n).1 power
  have le : n ≤ r := greatest.2 ⟨pos, X.picardClass H h, coeff⟩
  obtain ⟨B, root⟩ := greatest.1.2
  obtain ⟨m, hm⟩ := gen.surjective B
  change m • X.picardClass H h = B at hm
  have divides : r ∣ n := by
    refine ⟨m, gen.injective ?_⟩
    change n • X.picardClass H h = (r * m) • X.picardClass H h
    rw [mul_zsmul, hm, ← coeff, root]
  have same : n = r := le_antisymm le (Int.le_of_dvd pos divides)
  exact ⟨H, h, ampleH, gen, r, lower, upper, same ▸ power, greatest⟩

/-- Pass from the embedded image ideal to the smooth equation scheme, retaining
both the map over the field and the hyperplane sheaf on X. -/
theorem polarizedQuadricModel_of_presentation {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [Smooth s] (H : X.Modules)
    (presentation : HasPolarizedQuadricThreefold s H) : HasPolarizedSmoothQuadricModel s H := by
  obtain ⟨j, closed, overField, polar, F, nonzero, equation⟩ := presentation
  letI : IsClosedImmersion j := closed
  let D := quadricThreefoldIdeal k F
  obtain ⟨e, face⟩ := quadricPresentation j F equation
  have face' : e.hom ≫ D.subschemeι = j := face
  have triangle : e.hom ≫ D.subschemeι ≫ projToSpecCoeff k 4 = s := by
    rw [← Category.assoc, face', overField]
  have back : D.subschemeι ≫ projToSpecCoeff k 4 = e.inv ≫ s := by
    rw [← triangle, Iso.inv_hom_id_assoc]
  refine ⟨F, nonzero, ?_, e, triangle, ?_⟩
  · change Smooth (D.subschemeι ≫ projToSpecCoeff k 4)
    rw [back]
    infer_instance
  · change Nonempty (quadricThreefoldTwist (e.hom ≫ D.subschemeι) 1 ≅ H)
    rw [face']
    exact polar

/-- Uniqueness of the greatest positive divisor supplies the tensor-power input
of the two primitive recognition theorems on the very same polarization. -/
theorem rankOneHighIndexRecognitionStatement_proved : RankOneHighIndexRecognitionStatement.{u} := by
  refine fun k _ _ _ X s _ _ dim ample rho r index which => ?_
  letI : Stacks.Ample.IsInvertibleModule X (sheafDual (canonicalBundle s)) :=
    threefoldAnticanonicalInvertible s dim
  obtain ⟨H, h, ampleH, gen, n, _, _, power, greatest⟩ :=
    rankOneReductionStatement_proved k X s dim ample rho
  letI := h.toAlgebraicGeometry
  have same : n = r := greatest.unique index
  subst n
  refine ⟨H, h, ampleH, gen, power, ?_⟩
  rcases which with rfl | rfl
  · exact Or.inl ⟨rfl, indexFourPackage_proved.1 k X s dim H h ample rho ampleH gen power⟩
  · exact Or.inr ⟨rfl, polarizedQuadricModel_of_presentation s H
      (indexThreePackage_proved.1 k X s dim H h ample rho ampleH gen power)⟩

theorem rankOneHighIndexPackage_proved : RankOneHighIndexPackage.{u} :=
  ⟨rankOneHighIndexRecognitionStatement_proved,
    indexFourPackage_proved.2.1, indexFourPackage_proved.2.2,
    indexThreePackage_proved.2.1, indexThreePackage_proved.2.2⟩

end FanoThreefolds.PanelG
