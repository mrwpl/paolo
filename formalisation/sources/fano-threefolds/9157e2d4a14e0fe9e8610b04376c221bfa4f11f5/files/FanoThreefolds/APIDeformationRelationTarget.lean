import FanoThreefolds.APIGenusThreeDeformationTarget

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u
namespace FanoThreefolds.PanelF.API20261208

structure SchemeOverField (k : Type u) [Field k] where
  obj : Scheme.{u}
  map : obj ⟶ Spec (.of k)

/-- Isomorphism of actual schemes, retaining the given structure maps. -/
def OverIso {k : Type u} [Field k] (X Z : SchemeOverField k) : Prop :=
  ∃ e : X.obj ≅ Z.obj, e.hom ≫ Z.map = X.map

/-- The intrinsic Fano condition, with no index, genus or Picard label built in. -/
def FanoMember {k : Type u} [Field k] (X : SchemeOverField k) : Prop :=
  ∃ (v : IsProjectiveVariety k X.map) (sm : Smooth X.map)
    (dim : topologicalKrullDim X.obj = 3),
    letI := v
    letI := sm
    letI line := PanelG.threefoldAnticanonicalInvertible X.map dim
    Scheme.Modules.IsAmple X.obj (sheafDual (canonicalBundle X.map))

noncomputable def fiberObject {k : Type u} [Field k] {Y B : Scheme.{u}}
    (f : Y ⟶ B) (p : Spec (.of k) ⟶ B) : SchemeOverField k :=
  ⟨PanelE.API20261208.FamilyFiber f p, PanelE.API20261208.FamilyFiberMap f p⟩

/-- Actual smooth proper family; fibre hypotheses concern all rational points
of the stated original-field base, with no numerical labels assumed constant. -/
structure FanoFamily {k : Type u} [Field k] (B : Scheme.{u})
    (b : B ⟶ Spec (.of k)) where
  total : Scheme.{u}
  f : total ⟶ B
  smooth : Smooth f
  proper : IsProper f
  fano : ∀ p : Spec (.of k) ⟶ B, p ≫ b = 𝟙 _ → FanoMember (fiberObject f p)

/-- A single geometric family step over a connected separated finite-type base.
The two end schemes are compared with actual pullback fibres over k. -/
def FamilyLink {k : Type u} [Field k] (X Z : SchemeOverField k) : Prop :=
  ∃ (B : Scheme.{u}) (b : B ⟶ Spec (.of k)) (D : FanoFamily B b)
    (p q : Spec (.of k) ⟶ B),
    ConnectedSpace B ∧ LocallyOfFiniteType b ∧ QuasiCompact b ∧ IsSeparated b ∧
    p ≫ b = 𝟙 _ ∧ q ≫ b = 𝟙 _ ∧
    OverIso (fiberObject D.f p) X ∧ OverIso (fiberObject D.f q) Z

/-- A finite chain of actual family steps and changes of representative by
over-field isomorphism. Numerical deformation invariance is not assumed. -/
def DeformationEquivalent {k : Type u} [Field k]
    (X Z : SchemeOverField k) : Prop :=
  Relation.ReflTransGen (fun A C => OverIso A C ∨ FamilyLink A C) X Z

def IsomorphismCompatibility (k : Type u) [Field k] : Prop :=
  ∀ X X' Z Z' : SchemeOverField k, OverIso X X' → OverIso Z Z' →
    (DeformationEquivalent X Z ↔ DeformationEquivalent X' Z')

def FamilyMembership (k : Type u) [Field k] : Prop :=
  ∀ X Z : SchemeOverField k, FamilyLink X Z → DeformationEquivalent X Z

def ParameterComparison (k : Type u) [Field k] : Prop :=
  ∀ (B : Scheme.{u}) (b : B ⟶ Spec (.of k)) (D : FanoFamily B b),
    ConnectedSpace B → LocallyOfFiniteType b → QuasiCompact b → IsSeparated b →
    ∀ p q : Spec (.of k) ⟶ B, p ≫ b = 𝟙 _ → q ≫ b = 𝟙 _ →
      DeformationEquivalent (fiberObject D.f p) (fiberObject D.f q)

def FanoIsomorphismCompatibility (k : Type u) [Field k] : Prop :=
  ∀ X Z : SchemeOverField k, OverIso X Z → (FanoMember X ↔ FanoMember Z)

def BaseChangeComparison (k : Type u) [Field k] : Prop :=
  ∀ (B : Scheme.{u}) (b : B ⟶ Spec (.of k)) (D : FanoFamily B b)
    (T : Scheme.{u}) (c : T ⟶ Spec (.of k)) (g : T ⟶ B),
    g ≫ b = c →
    let h := pullback.snd D.f g
    Smooth h ∧ IsProper h ∧
    ∀ p : Spec (.of k) ⟶ T, p ≫ c = 𝟙 _ →
      OverIso (fiberObject h p) (fiberObject D.f (p ≫ g)) ∧
      FanoMember (fiberObject h p)

/-- The finite-chain relation is the least equivalence containing the actual
geometric links and changes of representative; this supports future catalogues. -/
def UniversalProperty (k : Type u) [Field k] : Prop :=
  ∀ r : SchemeOverField k → SchemeOverField k → Prop, Equivalence r →
    (∀ X Z, OverIso X Z → r X Z) → (∀ X Z, FamilyLink X Z → r X Z) →
    ∀ X Z, DeformationEquivalent X Z → r X Z

/-- A concrete application to the already accepted actual genus-three family. -/
def GenusThreeApplication (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] : Prop :=
  ∀ (X : Scheme.{u}) (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3), PanelE.LowGenus.AtVolume s dim 4 →
    ∃ Z : SchemeOverField k, PanelE.API20261208.QuarticMember Z.map ∧
      PanelE.API20261208.GenusThreeMember Z.map ∧ DeformationEquivalent ⟨X,s⟩ Z

def DeformationRelationStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    Equivalence (DeformationEquivalent (k := k)) ∧
    IsomorphismCompatibility k ∧ FamilyMembership k ∧ ParameterComparison k ∧
    FanoIsomorphismCompatibility k ∧ BaseChangeComparison k ∧ UniversalProperty k ∧
    GenusThreeApplication k

/-- Independently expanded audit type; the geometric definitions above remain
fixed and visible rather than becoming assumed family certificates. -/
def ExpandedDeformationRelationStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    Equivalence (DeformationEquivalent (k := k)) ∧
    (∀ X X' Z Z' : SchemeOverField k, OverIso X X' → OverIso Z Z' →
      (DeformationEquivalent X Z ↔ DeformationEquivalent X' Z')) ∧
    (∀ X Z : SchemeOverField k, FamilyLink X Z → DeformationEquivalent X Z) ∧
    (∀ (B : Scheme.{u}) (b : B ⟶ Spec (.of k)) (D : FanoFamily B b),
      ConnectedSpace B → LocallyOfFiniteType b → QuasiCompact b → IsSeparated b →
      ∀ p q : Spec (.of k) ⟶ B, p ≫ b = 𝟙 _ → q ≫ b = 𝟙 _ →
        DeformationEquivalent (fiberObject D.f p) (fiberObject D.f q)) ∧
    (∀ X Z : SchemeOverField k, OverIso X Z → (FanoMember X ↔ FanoMember Z)) ∧
    (∀ (B : Scheme.{u}) (b : B ⟶ Spec (.of k)) (D : FanoFamily B b)
      (T : Scheme.{u}) (c : T ⟶ Spec (.of k)) (g : T ⟶ B), g ≫ b = c →
      let h := pullback.snd D.f g
      Smooth h ∧ IsProper h ∧
      ∀ p : Spec (.of k) ⟶ T, p ≫ c = 𝟙 _ →
        OverIso (fiberObject h p) (fiberObject D.f (p ≫ g)) ∧
        FanoMember (fiberObject h p)) ∧
    (∀ r : SchemeOverField k → SchemeOverField k → Prop, Equivalence r →
      (∀ X Z, OverIso X Z → r X Z) → (∀ X Z, FamilyLink X Z → r X Z) →
      ∀ X Z, DeformationEquivalent X Z → r X Z) ∧
    (∀ (X : Scheme.{u}) (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
      (dim : topologicalKrullDim X = 3), PanelE.LowGenus.AtVolume s dim 4 →
      ∃ Z : SchemeOverField k, PanelE.API20261208.QuarticMember Z.map ∧
        PanelE.API20261208.GenusThreeMember Z.map ∧ DeformationEquivalent ⟨X,s⟩ Z)

example : DeformationRelationStatement.{u} = ExpandedDeformationRelationStatement.{u} := rfl

end FanoThreefolds.PanelF.API20261208
