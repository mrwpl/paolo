import FanoThreefolds.NativeGenusNineConstructionCoordinates

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
universe u

namespace FanoThreefolds.PanelE.GenusNine

/-- Ideal of the zero scheme of an actual section of O(1) in the primitive Plücker space. -/
noncomputable def hyperplaneIdeal (k : Type u) [Field k] (L : polyGrading k 13 1) :
    (AlgebraicGeometry.Proj (polyGrading k 13)).IdealSheafData :=
  letI := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
    (polyGrading k 13) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 13) (1 : ℤ)
  zeroScheme _ (twistingSheaf (polyGrading k 13) 1) (degreeSection (polyGrading k 13) 1 L)

/-- The scheme-theoretic intersection of the primitive Grassmannian with all three hyperplanes. -/
noncomputable def sectionIdeal (k : Type u) [Field k] (L : Fin 3 → polyGrading k 13 1) :
    (AlgebraicGeometry.Proj (polyGrading k 13)).IdealSheafData :=
  lagrangianIdeal k ⊔ ⨆ i : Fin 3, hyperplaneIdeal k (L i)

noncomputable abbrev sectionTwist {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 13)) (n : ℤ) : X.Modules :=
  (Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading k 13) n)

/-- Invariants on the supplied source with its restricted Plücker polarization. -/
def ModelConclusion {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 13)) : Prop :=
  let s := j ≫ projToSpecCoeff k 13
  let H := sectionTwist j 1
  let w := canonicalBundle s
  let A := sheafDual w
  IsProjectiveVariety k s ∧ Smooth s ∧ IsIntegral X ∧
    ∃ (dim : topologicalKrullDim X = 3) (_ : IsProper s)
      (_ : Stacks.Ample.IsInvertibleModule X H)
      (_ : Stacks.Ample.IsInvertibleModule X w)
      (invA : Stacks.Ample.IsInvertibleModule X A),
      Nonempty (w ≅ sectionTwist j (-1)) ∧ Nonempty (A ≅ H) ∧
      Scheme.Modules.IsAmple X H ∧ Scheme.Modules.IsAmple X A ∧
      selfIntersectionNumber k s (𝟙 X) 3 dim.le H = 16 ∧
      selfIntersectionNumber k s (𝟙 X) 3 dim.le A = 16 ∧
      (∀ g : ℤ, selfIntersectionNumber k s (𝟙 X) 3 dim.le A = 2 * g - 2 ↔ g = 9) ∧
      ∃ hH : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H,
        Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H hH)) ∧
        MMP.Mori.picardNumber s = 1 ∧
        IsGreatest {r : ℤ | 0 < r ∧ ∃ c : X.picardGroup,
          X.picardClass A ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA) = r • c} 1

def GenusNineConstructionStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 13)) [IsClosedImmersion j]
    (L : Fin 3 → polyGrading k 13 1), LinearIndependent k L →
    j.ker = sectionIdeal k L → Smooth (j ≫ projToSpecCoeff k 13) →
    topologicalKrullDim X = 3 → ModelConclusion j

end FanoThreefolds.PanelE.GenusNine
