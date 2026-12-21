import FanoThreefolds.NativeRankOneClassificationTarget

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open FanoThreefolds.PanelF.API20261208 (SchemeOverField FanoFamily deformation_equivalence)

universe u
namespace FanoThreefolds.PanelF.RankOneClassification

def LiteralKeys : Finset (ℤ × ℤ) :=
  {(4,1), (3,2), (2,1), (2,2), (2,3), (2,4), (2,5),
   (1,2), (1,4), (1,6), (1,8), (1,10), (1,12), (1,14), (1,16), (1,18), (1,22)}

variable {K : Type u} [Field K]

/-- Projectivity as a variety includes integrality. The ample sheaf is
the dual of the third relative differential forms of this map. -/
def ExpandedFano (S : SchemeOverField K) : Prop :=
  ∃ (v : IsProjectiveVariety K S.map) (sm : Smooth S.map)
    (dim : topologicalKrullDim S.obj = 3),
    letI := v
    letI := sm
    let M := Stacks.SheafOfModules.dualSheaf S.obj.presheaf S.obj.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms S.map 3)
    letI _ : Stacks.Ample.IsInvertibleModule S.obj M :=
      PanelG.threefoldAnticanonicalInvertible S.map dim
    Scheme.Modules.IsAmple S.obj M

def ExpandedRankOne (S : SchemeOverField K) : Prop :=
  ∃ v : IsProjectiveVariety K S.map, letI := v
    (Module.rank ℝ (MMP.Mori.OneCycle ℝ S.map ⧸
      MMP.Mori.OneCycle.numericallyTrivial S.map)).toENat = 1

/-- The index is maximal among positive divisors in integral Picard.
The degree is determined by a triple intersection on the same scheme. -/
def ExpandedLabel (S : SchemeOverField K) (r d : ℤ) : Prop :=
  ExpandedRankOne S ∧
  IsGreatest {n : ℤ | 0 < n ∧
    ∃ (v : IsProjectiveVariety K S.map) (sm : Smooth S.map)
      (dim : topologicalKrullDim S.obj = 3),
      letI := v
      letI := sm
      let M := Stacks.SheafOfModules.dualSheaf S.obj.presheaf S.obj.ringCatSheaf.2
        (Scheme.Hom.relativeDifferentialForms S.map 3)
      let line := PanelG.threefoldAnticanonicalInvertible S.map dim
      let h := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ M).2 line
      ∃ L : S.obj.picardGroup, S.obj.picardClass M h = n • L} r ∧
  ∃ (v : IsProjectiveVariety K S.map) (sm : Smooth S.map)
    (dim : topologicalKrullDim S.obj = 3),
    letI := v
    letI := sm
    let M := Stacks.SheafOfModules.dualSheaf S.obj.presheaf S.obj.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms S.map 3)
    letI _ : Stacks.Ample.IsInvertibleModule S.obj M :=
      PanelG.threefoldAnticanonicalInvertible S.map dim
    intersectionNumber K S.map (𝟙 S.obj) 3 dim.le (fun _ : Fin 3 => M) = r ^ 3 * d

/-- Each step is an isomorphism over K or a pair of actual rational fibres
of a smooth proper family whose rational fibres are all Fano. -/
def ExpandedChain (S T : SchemeOverField K) : Prop :=
  Relation.ReflTransGen (fun U V : SchemeOverField K =>
    (∃ e : U.obj ≅ V.obj, e.hom ≫ V.map = U.map) ∨
    ∃ (B : Scheme.{u}) (b : B ⟶ Spec (.of K)) (D : FanoFamily B b)
      (p q : Spec (.of K) ⟶ B),
      ConnectedSpace B ∧ LocallyOfFiniteType b ∧ QuasiCompact b ∧ IsSeparated b ∧
      p ≫ b = 𝟙 _ ∧ q ≫ b = 𝟙 _ ∧
      (∃ e : pullback D.f p ≅ U.obj, e.hom ≫ U.map = pullback.snd D.f p) ∧
      (∃ e : pullback D.f q ≅ V.obj, e.hom ≫ V.map = pullback.snd D.f q)) S T

abbrev ExpandedObjects (k : Type u) [Field k] :=
  {S : SchemeOverField k // ExpandedFano S ∧ ExpandedRankOne S}

/-- Pull back the literal chain relation along the forgetful map on
endpoints. Its equivalence proof is the accepted geometric one. -/
def expandedSetoid (k : Type u) [Field k] : Setoid (ExpandedObjects k) :=
  Setoid.comap (fun S : ExpandedObjects k => S.val)
    ⟨ExpandedChain, deformation_equivalence (k := k)⟩

def ExpandedOver (k : Type u) [Field k] : Prop :=
  (∀ S T : ExpandedObjects k,
    Quotient.mk (expandedSetoid k) S = Quotient.mk (expandedSetoid k) T ↔
      ExpandedChain S.val T.val) ∧
  (∃ e : Quotient (expandedSetoid k) ≃ {p : ℤ × ℤ // p ∈ LiteralKeys},
    (∀ (S : ExpandedObjects k) (p : ℤ × ℤ),
      (e (Quotient.mk (expandedSetoid k) S)).val = p ↔ ExpandedLabel S.val p.1 p.2) ∧
    ∀ p : {a : ℤ × ℤ // a ∈ LiteralKeys}, ∃ S : ExpandedObjects k,
      Quotient.mk (expandedSetoid k) S = e.symm p ∧ ExpandedLabel S.val p.val.1 p.val.2) ∧
  Finite (Quotient (expandedSetoid k)) ∧ Nat.card (Quotient (expandedSetoid k)) = 17

def ExpandedRankOneClassificationStatement : Prop :=
  (∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k], ExpandedOver k) ∧
  ExpandedOver ℂ

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem rankOneClassification_contract_eq :
    RankOneClassificationStatement.{u} = ExpandedRankOneClassificationStatement.{u} := rfl

#check RankOneClassificationStatement.{u}
#check ExpandedRankOneClassificationStatement.{u}
#check ClassifiedOver ℂ
#print FanoFamily
#print ExpandedChain
#print ExpandedOver
#print axioms rankOneClassification_contract_eq

end FanoThreefolds.PanelF.RankOneClassification
