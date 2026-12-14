import FanoThreefolds.NativeGenusNineExistenceTarget

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelE.GenusNine.Existence

/-- Expansion of the coefficient evaluation, the literal ideal, and the invariants on the fiber. -/
def ExpandedGenusNineExistenceStatement : Prop :=
  Fintype.card (Fin 3 × Fin 14) = 42 ∧
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    ∃ V : (Spec (.of (MvPolynomial (Fin 3 × Fin 14) k))).Opens,
      (∃ f : Fin 3 → polyGrading k 13 1,
        (Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (algebraMap k k)
          (fun p : Fin 3 × Fin 14 => (f p.1).val.coeff (Finsupp.single p.2 1)))))
          (IsLocalRing.closedPoint k) ∈ V) ∧
      ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] [Algebra k K] (f : Fin 3 → polyGrading K 13 1),
        (Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (algebraMap k K)
          (fun p : Fin 3 × Fin 14 => (f p.1).val.coeff (Finsupp.single p.2 1)))))
          (IsLocalRing.closedPoint K) ∈ V →
        let I := (Grassmannian.pluckerMap.{u} 3 6).ker.comap (toOrderedPlucker K) ⊔
          ⨆ t : Fin 3, hyperplaneIdeal K (f t)
        let Y := I.subscheme
        let j := I.subschemeι
        let s := j ≫ projToSpecCoeff K 13
        let H := (Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading K 13) (1 : ℤ))
        let w := Scheme.Hom.relativeDifferentialForms s 3
        let A := Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatSheaf.2 w
        LinearIndependent K f ∧ Nonempty Y ∧ topologicalKrullDim Y = 3 ∧
          SmoothOfRelativeDimension 3 s ∧ IsProjectiveVariety K s ∧ Smooth s ∧ IsIntegral Y ∧
          ∃ (dim : topologicalKrullDim Y = 3) (_ : IsProper s)
            (_ : Stacks.Ample.IsInvertibleModule Y H) (_ : Stacks.Ample.IsInvertibleModule Y w)
            (inv : Stacks.Ample.IsInvertibleModule Y A),
            Nonempty (w ≅ (Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading K 13) (-1 : ℤ))) ∧
            Nonempty (A ≅ H) ∧ Scheme.Modules.IsAmple Y H ∧ Scheme.Modules.IsAmple Y A ∧
            selfIntersectionNumber K s (𝟙 Y) 3 dim.le H = 16 ∧
            selfIntersectionNumber K s (𝟙 Y) 3 dim.le A = 16 ∧
            (∀ n : ℤ, selfIntersectionNumber K s (𝟙 Y) 3 dim.le A = 2 * n - 2 ↔ n = 9) ∧
            ∃ h : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf H,
              Function.Bijective (zmultiplesHom Y.picardGroup (Y.picardClass H h)) ∧
              MMP.Mori.picardNumber s = 1 ∧
              IsGreatest {n : ℤ | 0 < n ∧ ∃ c : Y.picardGroup,
                Y.picardClass A ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 inv) = n • c} 1

theorem genusNineExistence_contract_eq :
  GenusNineExistenceStatement.{u} = ExpandedGenusNineExistenceStatement.{u} := rfl

#check GenusNineExistenceStatement.{u}
#check ExpandedGenusNineExistenceStatement.{u}
#print axioms genusNineExistence_contract_eq

end FanoThreefolds.PanelE.GenusNine.Existence
