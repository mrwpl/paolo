import FanoThreefolds.NativeGenusSixConstructionModel

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u

namespace FanoThreefolds.PanelE.GenusSix

/-- The supplied embedding identifies its source with the literal closed intersection
over the original field and identifies their restricted hyperplane bundles. -/
def SuppliedIdentification {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 10))
    (L : Fin 3 → polyGrading k 10 1) (Q : QuadraticSection L) : Prop :=
  let I := sectionIdeal L Q
  ∃ e : X ≅ I.subscheme, e.hom ≫ I.subschemeι = j ∧
    e.hom ≫ (I.subschemeι ≫ projToSpecCoeff k 10) = s ∧
    Nonempty ((Scheme.Modules.pullback e.hom).obj (PanelG.RegularCut.cutTwist I.subschemeι 1) ≅
      PanelG.RegularCut.cutTwist j 1)

def ModelConclusion {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 10)) : Prop :=
  let H := PanelG.RegularCut.cutTwist j 1
  let w := canonicalBundle s
  let A := sheafDual w
  IsProjectiveVariety k s ∧ Smooth s ∧ IsIntegral X ∧
    ∃ (d : topologicalKrullDim X = 3) (_ : IsProper s)
      (_ : Stacks.Ample.IsInvertibleModule X H)
      (_ : Stacks.Ample.IsInvertibleModule X w)
      (invA : Stacks.Ample.IsInvertibleModule X A),
      Nonempty (w ≅ PanelG.RegularCut.cutTwist j (-1)) ∧ Nonempty (A ≅ H) ∧
      Scheme.Modules.IsAmple X H ∧ Scheme.Modules.IsAmple X A ∧
      selfIntersectionNumber k s (𝟙 X) 3 d.le H = 10 ∧
      selfIntersectionNumber k s (𝟙 X) 3 d.le A = 10 ∧
      (∀ g : ℤ, selfIntersectionNumber k s (𝟙 X) 3 d.le A = 2 * g - 2 ↔ g = 6) ∧
      ∃ hH : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H,
        Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H hH)) ∧
        MMP.Mori.picardNumber s = 1 ∧
        IsGreatest {r : ℤ | 0 < r ∧ ∃ c : X.picardGroup,
          X.picardClass A ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA) =
            r • c} 1

/-- Smooth expected-dimensional intersections in either position of the cone vertex. -/
def GenusSixConstructionStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 10))
    [IsClosedImmersion j] (L : Fin 3 → polyGrading k 10 1) (Q : QuadraticSection L),
    LinearIndependent k L → j ≫ projToSpecCoeff k 10 = s → j.ker = sectionIdeal L Q →
    Smooth s → topologicalKrullDim X = 3 → SuppliedIdentification s j L Q ∧ ModelConclusion s j

end FanoThreefolds.PanelE.GenusSix
