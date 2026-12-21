import FanoThreefolds.NativeFamilyCertificatesTarget

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open FanoThreefolds.PanelF.API20261208 (SchemeOverField FanoFamily)

universe u
namespace FanoThreefolds.PanelF.FamilyCertificates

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
    letI line : Stacks.Ample.IsInvertibleModule S.obj M :=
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
    letI line : Stacks.Ample.IsInvertibleModule S.obj M :=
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

def ExpandedFamilyCertificatesStatement : Prop :=
  LiteralKeys.card = 17 ∧
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    (∀ a ∈ LiteralKeys,
      (∃ S : SchemeOverField k, ExpandedFano S ∧ ExpandedLabel S a.1 a.2) ∧
      ∀ S T : SchemeOverField k, (ExpandedFano S ∧ ExpandedLabel S a.1 a.2) →
        (ExpandedChain S T ↔ ExpandedFano T ∧ ExpandedLabel T a.1 a.2)) ∧
    (∀ S : SchemeOverField k, (ExpandedFano S ∧ ExpandedRankOne S) →
      ∃ a ∈ LiteralKeys, ExpandedLabel S a.1 a.2 ∧
        ∀ b : ℤ × ℤ, ExpandedLabel S b.1 b.2 → b = a) ∧
    ∀ S T : SchemeOverField k, (ExpandedFano S ∧ ExpandedRankOne S) →
      (ExpandedFano T ∧ ExpandedRankOne T) →
      (ExpandedChain S T ↔ ∃ a ∈ LiteralKeys, ExpandedLabel S a.1 a.2 ∧ ExpandedLabel T a.1 a.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem familyCertificates_contract_eq :
    FamilyCertificatesStatement.{u} = ExpandedFamilyCertificatesStatement.{u} := rfl

#check FamilyCertificatesStatement.{u}
#check ExpandedFamilyCertificatesStatement.{u}
#print FanoFamily
#print axioms familyCertificates_contract_eq

end FanoThreefolds.PanelF.FamilyCertificates
