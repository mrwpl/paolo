import FanoThreefolds.NativeGenusSixExistenceTarget

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra FanoThreefolds.recognitionDivisorInvertible

namespace FanoThreefolds.PanelE.GenusSix.Existence

set_option maxRecDepth 4096 in
/-- Independent expansion of the two coefficient schemes, the projective
vertex, the equations on the plane, and the intrinsic polarized conclusions. -/
def ExpandedGenusSixExistenceStatement : Prop :=
  Fintype.card ((Fin 3 × Fin 11) ⊕ {p : Fin 11 × Fin 11 // p.1 ≤ p.2}) = 99 ∧
  Fintype.card ((Fin 3 × Fin 10) ⊕ {p : Fin 11 × Fin 11 // p.1 ≤ p.2}) = 96 ∧
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    ∃ (ordinary : (Spec (.of (MvPolynomial
        ((Fin 3 × Fin 11) ⊕ {p : Fin 11 × Fin 11 // p.1 ≤ p.2}) k))).Opens)
      (special : (Spec (.of (MvPolynomial
        ((Fin 3 × Fin 10) ⊕ {p : Fin 11 × Fin 11 // p.1 ≤ p.2}) k))).Opens),
      (∃ a : ((Fin 3 × Fin 11) ⊕ {p : Fin 11 × Fin 11 // p.1 ≤ p.2}) → k,
        (Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (algebraMap k k) a)))
          (IsLocalRing.closedPoint k) ∈ ordinary) ∧
      (∃ b : ((Fin 3 × Fin 10) ⊕ {p : Fin 11 × Fin 11 // p.1 ≤ p.2}) → k,
        (Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (algebraMap k k) b)))
          (IsLocalRing.closedPoint k) ∈ special) ∧
      ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] [Algebra k K],
        let vertex := Vertex.inclusion K (Vertex.origin K)
        let fibre := fun (forms : Fin 3 → polyGrading K 10 1) (F : polyGrading K 10 2) =>
          let plane : (AlgebraicGeometry.Proj (polyGrading K 10)).IdealSheafData :=
            ⨆ i : Fin 3, PanelG.RegularCut.equationIdeal (forms i)
          let degreeTwo := (Scheme.Modules.pullback plane.subschemeι).obj
            (twistingSheaf (polyGrading K 10) 2)
          letI : Stacks.Ample.IsInvertibleModule plane.subscheme degreeTwo :=
            PanelG.RegularCut.cutTwistInvertible plane.subschemeι 2
          let q : Γ(degreeTwo, ⊤) := pullbackGlobalSections plane.subschemeι
            (twistingSheaf (polyGrading K 10) 2) (degreeSection (polyGrading K 10) 2 F)
          let quad := zeroScheme plane.subscheme degreeTwo q
          let I : (AlgebraicGeometry.Proj (polyGrading K 10)).IdealSheafData :=
            (⨆ i : Fin 5, PanelG.RegularCut.equationIdeal
              (⟨MvPolynomial.rename (Fin.succ : Fin 10 → Fin 11) (PanelB.pluckerQuadrics K i).val,
                MvPolynomial.IsHomogeneous.rename_isHomogeneous (PanelB.pluckerQuadrics K i).property⟩ :
                polyGrading K 10 2)) ⊔ (quad.subschemeι ≫ plane.subschemeι).ker
          let Y := I.subscheme
          let j := I.subschemeι
          let s := j ≫ projToSpecCoeff K 10
          let H := (Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading K 10) (1 : ℤ))
          let omega := Scheme.Hom.relativeDifferentialForms s 3
          let A := Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatSheaf.2 omega
          LinearIndependent K forms ∧ vertex ∉ Set.range j ∧ Nonempty Y ∧
            topologicalKrullDim Y = 3 ∧ SmoothOfRelativeDimension 3 s ∧
            (∃ e : Y ≅ I.subscheme, e.hom ≫ I.subschemeι = j ∧
              e.hom ≫ (I.subschemeι ≫ projToSpecCoeff K 10) = s ∧
              Nonempty ((Scheme.Modules.pullback e.hom).obj ((Scheme.Modules.pullback
                I.subschemeι).obj (twistingSheaf (polyGrading K 10) 1)) ≅ H)) ∧
            IsProjectiveVariety K s ∧ Smooth s ∧ IsIntegral Y ∧
            ∃ (d : topologicalKrullDim Y = 3) (_ : IsProper s)
              (_ : Stacks.Ample.IsInvertibleModule Y H)
              (_ : Stacks.Ample.IsInvertibleModule Y omega)
              (ha : Stacks.Ample.IsInvertibleModule Y A),
              Nonempty (omega ≅ (Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading K 10) (-1 : ℤ))) ∧
              Nonempty (A ≅ H) ∧ Scheme.Modules.IsAmple Y H ∧ Scheme.Modules.IsAmple Y A ∧
              selfIntersectionNumber K s (𝟙 Y) 3 d.le H = 10 ∧
              selfIntersectionNumber K s (𝟙 Y) 3 d.le A = 10 ∧
              (∀ g : ℤ, selfIntersectionNumber K s (𝟙 Y) 3 d.le A = 2 * g - 2 ↔ g = 6) ∧
              ∃ h : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf H,
                Function.Bijective (zmultiplesHom Y.picardGroup (Y.picardClass H h)) ∧
                MMP.Mori.picardNumber s = 1 ∧
                IsGreatest {r : ℤ | 0 < r ∧ ∃ c : Y.picardGroup,
                  Y.picardClass A ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 ha) =
                    r • c} 1
        (∀ a : ((Fin 3 × Fin 11) ⊕ {p : Fin 11 × Fin 11 // p.1 ≤ p.2}) → K,
          (Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (algebraMap k K) a)))
            (IsLocalRing.closedPoint K) ∈ ordinary →
          let forms : Fin 3 → polyGrading K 10 1 := fun i =>
            ⟨∑ j : Fin 11, MvPolynomial.C (a (Sum.inl (i,j))) * MvPolynomial.X j,
              MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => MvPolynomial.isHomogeneous_C_mul_X _ j⟩
          let F : polyGrading K 10 2 :=
            ⟨∑ t : {p : Fin 11 × Fin 11 // p.1 ≤ p.2}, MvPolynomial.C (a (Sum.inr t)) *
                (MvPolynomial.X t.val.1 * MvPolynomial.X t.val.2),
              MvPolynomial.IsHomogeneous.sum _ _ _ fun t _ =>
                ((MvPolynomial.isHomogeneous_X K t.val.1).mul (MvPolynomial.isHomogeneous_X K t.val.2)).C_mul _⟩
          (∃ i : Fin 3, (forms i).val.coeff (Finsupp.single 0 1) ≠ 0) ∧
          vertex ∉ (⨆ i : Fin 3, PanelG.RegularCut.equationIdeal (forms i)).support ∧ fibre forms F) ∧
        (∀ b : ((Fin 3 × Fin 10) ⊕ {p : Fin 11 × Fin 11 // p.1 ≤ p.2}) → K,
          (Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (algebraMap k K) b)))
            (IsLocalRing.closedPoint K) ∈ special →
          let forms : Fin 3 → polyGrading K 10 1 := fun i =>
            ⟨∑ j : Fin 10, MvPolynomial.C (b (Sum.inl (i,j))) * MvPolynomial.X j.succ,
              MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => MvPolynomial.isHomogeneous_C_mul_X _ j.succ⟩
          let F : polyGrading K 10 2 :=
            ⟨∑ t : {p : Fin 11 × Fin 11 // p.1 ≤ p.2}, MvPolynomial.C (b (Sum.inr t)) *
                (MvPolynomial.X t.val.1 * MvPolynomial.X t.val.2),
              MvPolynomial.IsHomogeneous.sum _ _ _ fun t _ =>
                ((MvPolynomial.isHomogeneous_X K t.val.1).mul (MvPolynomial.isHomogeneous_X K t.val.2)).C_mul _⟩
          (∀ i : Fin 3, (forms i).val.coeff (Finsupp.single 0 1) = 0) ∧
          vertex ∈ (⨆ i : Fin 3, PanelG.RegularCut.equationIdeal (forms i)).support ∧
          F.val.coeff (Finsupp.single 0 2) ≠ 0 ∧ fibre forms F)

set_option maxRecDepth 4096 in
theorem genusSixExistence_contract_eq :
    GenusSixExistenceStatement.{u} = ExpandedGenusSixExistenceStatement.{u} := rfl

#check GenusSixExistenceStatement.{u}
#check ExpandedGenusSixExistenceStatement.{u}
#print axioms genusSixExistence_contract_eq

end FanoThreefolds.PanelE.GenusSix.Existence
