import FanoThreefolds.NativeGenusTwelveExistenceTarget

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
namespace FanoThreefolds.PanelE.GenusTwelve.Existence

set_option maxRecDepth 4096 in
/-- Literal coefficient space, field points, matrices, scheme-theoretic
equations, geometric rank condition and intrinsic polarized conclusions. -/
def ExpandedGenusTwelveExistenceStatement : Prop :=
  Fintype.card (Fin 3 × {p : Fin 7 × Fin 7 // p.1 < p.2}) = 63 ∧
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    ∃ V : (Spec (.of (MvPolynomial (Fin 3 × {p : Fin 7 × Fin 7 // p.1 < p.2}) k))).Opens,
      (∃ b : Fin 3 × {p : Fin 7 × Fin 7 // p.1 < p.2} → k,
        (Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (algebraMap k k) b)))
          (IsLocalRing.closedPoint k) ∈ V) ∧
      ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] [Algebra k K]
        (b : Fin 3 × {p : Fin 7 × Fin 7 // p.1 < p.2} → K),
        (Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (algebraMap k K) b)))
          (IsLocalRing.closedPoint K) ∈ V →
        let forms : Fin 3 → Matrix (Fin 7) (Fin 7) K := fun r => Matrix.of fun i j =>
          if h : i < j then b (r, ⟨(i, j), h⟩)
          else if h : j < i then -b (r, ⟨(j, i), h⟩)
          else 0
        let n := Grassmannian.pluckerDim 4 7
        let π := (Stacks.AlgebraicGeometry.ProjBaseChange.polynomialComparison K n).iso.inv ≫
          projectiveSpaceOver.toIntegralAtUniverse n (Spec (.of K))
        let I : (AlgebraicGeometry.Proj (polyGrading K n)).IdealSheafData :=
          (Grassmannian.pluckerMap.{u} 4 7).ker.comap π ⊔
            ⨆ t : Fin 3, ⨆ a : Fin 7, PanelG.RegularCut.equationIdeal
              (∑ q : Fin 3 ↪ Fin 7, if q 0 < q 1 ∧ q 2 = a then
                forms t (q 0) (q 1) •
                  (⟨MvPolynomial.X (Grassmannian.pluckerIndexEquiv 4 7 q),
                    MvPolynomial.isHomogeneous_X K _⟩ : polyGrading K n 1)
                else 0 : polyGrading K n 1)
        let Y := I.subscheme
        let i := I.subschemeι
        let p := i ≫ projToSpecCoeff K n
        ((∀ r x, forms r x x = 0) ∧ (∀ r x y, forms r x y = -forms r y x) ∧
          ∀ (E : Type u) [Field E] [IsAlgClosed E] [Algebra K E] (t : Fin 3 → E),
            t ≠ 0 → Matrix.rank (∑ r : Fin 3, t r • (forms r).map (algebraMap K E)) = 6) ∧
          Nonempty Y ∧ topologicalKrullDim Y = 3 ∧ SmoothOfRelativeDimension 3 p ∧
          let H := (Scheme.Modules.pullback i).obj (twistingSheaf (polyGrading K n) (1 : ℤ))
          let topForms := Scheme.Hom.relativeDifferentialForms p 3
          let anti := Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatSheaf.2 topForms
          (∃ e : Y ≅ I.subscheme, e.hom ≫ I.subschemeι = i ∧
            e.hom ≫ (I.subschemeι ≫ projToSpecCoeff K n) = p ∧
            Nonempty ((Scheme.Modules.pullback e.hom).obj ((Scheme.Modules.pullback
              I.subschemeι).obj (twistingSheaf (polyGrading K n) 1)) ≅ H)) ∧
          IsProjectiveVariety K p ∧ Smooth p ∧ IsIntegral Y ∧
            ∃ (d : topologicalKrullDim Y = 3) (_ : IsProper p)
              (_ : Stacks.Ample.IsInvertibleModule Y H)
              (_ : Stacks.Ample.IsInvertibleModule Y topForms)
              (ha : Stacks.Ample.IsInvertibleModule Y anti),
              Nonempty (topForms ≅ (Scheme.Modules.pullback i).obj
                (twistingSheaf (polyGrading K n) (-1 : ℤ))) ∧ Nonempty (anti ≅ H) ∧
              Scheme.Modules.IsAmple Y H ∧ Scheme.Modules.IsAmple Y anti ∧
              selfIntersectionNumber K p (𝟙 Y) 3 d.le H = 22 ∧
              selfIntersectionNumber K p (𝟙 Y) 3 d.le anti = 22 ∧
              (∀ genus : ℤ, selfIntersectionNumber K p (𝟙 Y) 3 d.le anti = 2 * genus - 2 ↔
                genus = 12) ∧
              ∃ h : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf H,
                Function.Bijective (zmultiplesHom Y.picardGroup (Y.picardClass H h)) ∧
                MMP.Mori.picardNumber p = 1 ∧
                IsGreatest {n : ℤ | 0 < n ∧ ∃ line : Y.picardGroup,
                  Y.picardClass anti
                    ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ anti).2 ha) =
                    n • line} 1

set_option maxRecDepth 4096 in
theorem genusTwelveExistence_contract_eq :
    GenusTwelveExistenceStatement.{u} = ExpandedGenusTwelveExistenceStatement.{u} := rfl

#check GenusTwelveExistenceStatement.{u}
#check ExpandedGenusTwelveExistenceStatement.{u}
#print axioms genusTwelveExistence_contract_eq

end FanoThreefolds.PanelE.GenusTwelve.Existence
