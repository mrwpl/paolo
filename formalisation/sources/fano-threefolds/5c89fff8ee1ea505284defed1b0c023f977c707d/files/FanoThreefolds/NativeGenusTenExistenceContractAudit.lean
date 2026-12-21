import FanoThreefolds.NativeGenusTenExistenceTarget

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelE.GenusTen.Existence

set_option maxRecDepth 4096 in
/-- Expansion of both field-valued points, the two rows, the split skew matrix,
all 35 Pfaffians and the polarized assertions on the literal closed section. -/
def ExpandedGenusTenExistenceStatement : Prop :=
  Fintype.card (Fin 2 × Fin 14) = 28 ∧
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    ∃ V : (Spec (.of (MvPolynomial (Fin 2 × Fin 14) k))).Opens,
      (∃ b : Fin 2 × Fin 14 → k,
        (Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (algebraMap k k) b)))
          (IsLocalRing.closedPoint k) ∈ V) ∧
      ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] [Algebra k K]
        (b : Fin 2 × Fin 14 → K),
        (Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (algebraMap k K) b)))
          (IsLocalRing.closedPoint K) ∈ V →
        let forms : Fin 2 → polyGrading K 13 1 := fun r =>
          ⟨∑ c : Fin 14, MvPolynomial.C (b (r,c)) * MvPolynomial.X c,
            MvPolynomial.IsHomogeneous.sum _ _ _ fun c _ =>
              MvPolynomial.isHomogeneous_C_mul_X _ c⟩
        let z : Fin 14 → polyGrading K 13 1 :=
          fun t => ⟨MvPolynomial.X t, MvPolynomial.isHomogeneous_X K t⟩
        let m : Fin 7 → Fin 7 → polyGrading K 13 1 :=
          ![![0, -z 9, z 10, -z 11, z 6, -z 7, z 8],
            ![z 9, 0, z 8, z 7, z 12, z 0, z 1],
            ![-z 10, -z 8, 0, z 6, z 2, z 13, z 3],
            ![z 11, -z 7, -z 6, 0, z 4, z 5, -(z 12 + z 13)],
            ![-z 6, -z 12, -z 2, -z 4, 0, z 11, z 10],
            ![z 7, -z 0, -z 13, -z 5, -z 11, 0, z 9],
            ![-z 8, -z 1, -z 3, z 12 + z 13, -z 10, -z 9, 0]]
        let product (u v : polyGrading K 13 1) : polyGrading K 13 2 :=
          ⟨u.val * v.val, u.property.mul v.property⟩
        let pf (a b c d : Fin 7) :=
          product (m a b) (m c d) - product (m a c) (m b d) + product (m a d) (m b c)
        let equations : Fin 35 → polyGrading K 13 2 :=
          ![pf 0 1 2 3, pf 0 1 2 4, pf 0 1 2 5, pf 0 1 2 6, pf 0 1 3 4,
            pf 0 1 3 5, pf 0 1 3 6, pf 0 1 4 5, pf 0 1 4 6, pf 0 1 5 6,
            pf 0 2 3 4, pf 0 2 3 5, pf 0 2 3 6, pf 0 2 4 5, pf 0 2 4 6,
            pf 0 2 5 6, pf 0 3 4 5, pf 0 3 4 6, pf 0 3 5 6, pf 0 4 5 6,
            pf 1 2 3 4, pf 1 2 3 5, pf 1 2 3 6, pf 1 2 4 5, pf 1 2 4 6,
            pf 1 2 5 6, pf 1 3 4 5, pf 1 3 4 6, pf 1 3 5 6, pf 1 4 5 6,
            pf 2 3 4 5, pf 2 3 4 6, pf 2 3 5 6, pf 2 4 5 6, pf 3 4 5 6]
        let I : (AlgebraicGeometry.Proj (polyGrading K 13)).IdealSheafData :=
          (⨆ a : Fin 35, PanelG.RegularCut.equationIdeal (equations a)) ⊔
            ⨆ b : Fin 2, PanelG.RegularCut.equationIdeal (forms b)
        let Y := I.subscheme
        let i := I.subschemeι
        let p := i ≫ projToSpecCoeff K 13
        LinearIndependent K forms ∧ Nonempty Y ∧ topologicalKrullDim Y = 3 ∧
          SmoothOfRelativeDimension 3 p ∧
          let H := (Scheme.Modules.pullback i).obj (twistingSheaf (polyGrading K 13) (1 : ℤ))
          let topForms := Scheme.Hom.relativeDifferentialForms p 3
          let anti := Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatSheaf.2 topForms
          (∃ e : Y ≅ I.subscheme, e.hom ≫ I.subschemeι = i ∧
            e.hom ≫ (I.subschemeι ≫ projToSpecCoeff K 13) = p ∧
            Nonempty ((Scheme.Modules.pullback e.hom).obj ((Scheme.Modules.pullback
              I.subschemeι).obj (twistingSheaf (polyGrading K 13) 1)) ≅ H)) ∧
          IsProjectiveVariety K p ∧ Smooth p ∧ IsIntegral Y ∧
            ∃ (d : topologicalKrullDim Y = 3) (_ : IsProper p)
              (_ : Stacks.Ample.IsInvertibleModule Y H)
              (_ : Stacks.Ample.IsInvertibleModule Y topForms)
              (ha : Stacks.Ample.IsInvertibleModule Y anti),
              Nonempty (topForms ≅ (Scheme.Modules.pullback i).obj
                (twistingSheaf (polyGrading K 13) (-1 : ℤ))) ∧ Nonempty (anti ≅ H) ∧
              Scheme.Modules.IsAmple Y H ∧ Scheme.Modules.IsAmple Y anti ∧
              selfIntersectionNumber K p (𝟙 Y) 3 d.le H = 18 ∧
              selfIntersectionNumber K p (𝟙 Y) 3 d.le anti = 18 ∧
              (∀ genus : ℤ, selfIntersectionNumber K p (𝟙 Y) 3 d.le anti = 2 * genus - 2 ↔
                genus = 10) ∧
              ∃ h : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf H,
                Function.Bijective (zmultiplesHom Y.picardGroup (Y.picardClass H h)) ∧
                MMP.Mori.picardNumber p = 1 ∧
                IsGreatest {n : ℤ | 0 < n ∧ ∃ line : Y.picardGroup,
                  Y.picardClass anti
                    ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ anti).2 ha) =
                    n • line} 1

set_option maxRecDepth 4096 in
theorem genusTenExistence_contract_eq :
    GenusTenExistenceStatement.{u} = ExpandedGenusTenExistenceStatement.{u} := rfl

#check GenusTenExistenceStatement.{u}
#check ExpandedGenusTenExistenceStatement.{u}
#print axioms genusTenExistence_contract_eq

end FanoThreefolds.PanelE.GenusTen.Existence
