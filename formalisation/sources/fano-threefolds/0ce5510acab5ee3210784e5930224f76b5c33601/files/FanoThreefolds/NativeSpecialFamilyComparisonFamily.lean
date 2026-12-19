import FanoThreefolds.APIDeformationRelationUnit02

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open FanoThreefolds.PanelF.API20261208

universe u
namespace FanoThreefolds.PanelF.SpecialFamilyComparison

variable {k : Type u} [Field k] {Y B : Scheme.{u}}

/-- A presentation of a fibre on its given source, before restricting the base. -/
def Presented (f : Y ⟶ B) (p : Spec (.of k) ⟶ B) (X : SchemeOverField k) : Prop :=
  ∃ a : X.obj ⟶ Y, IsPullback a X.map f p

/-- A marked rational point in the open with its supplied fibre. -/
def Marked (b : B ⟶ Spec (.of k)) (f : Y ⟶ B) (U : B.Opens) (X : SchemeOverField k) : Prop :=
  ∃ p : Spec (.of k) ⟶ B, p ≫ b = 𝟙 _ ∧ p (IsLocalRing.closedPoint k) ∈ U ∧ Presented f p X

theorem Presented.restrict {f : Y ⟶ B} {U : B.Opens} {p : Spec (.of k) ⟶ B}
    {X : SchemeOverField k} (m : Presented f p X) (t : Spec (.of k) ⟶ U.toScheme)
    (eq : t ≫ U.ι = p) : Presented (f ∣_ U) t X := by
  obtain ⟨g,sq⟩ := m
  let outer := (isPullback_morphismRestrict f U).flip
  have comm : g ≫ f = (X.map ≫ t) ≫ U.ι := by rw [Category.assoc,eq]; exact sq.w
  let a := outer.lift g (X.map ≫ t) comm
  have left : a ≫ (f ⁻¹ᵁ U).ι = g := outer.lift_fst _ _ _
  have right : a ≫ f ∣_ U = X.map ≫ t := outer.lift_snd _ _ _
  exact ⟨a,IsPullback.of_right (h₁₂ := (f ⁻¹ᵁ U).ι) (h₂₂ := U.ι)
    (by rw [left,eq]; exact sq) right outer⟩

theorem Presented.iso {f : Y ⟶ B} {p : Spec (.of k) ⟶ B} {X : SchemeOverField k}
    (m : Presented f p X) : OverIso (fiberObject f p) X := by
  obtain ⟨a,sq⟩ := m
  have standard := IsPullback.of_hasPullback f p
  exact ⟨standard.isoIsPullback _ _ sq,standard.isoIsPullback_hom_snd _ _ sq⟩

theorem Marked.lift {b : B ⟶ Spec (.of k)} {f : Y ⟶ B} {U : B.Opens}
    {X : SchemeOverField k} (m : Marked b f U X) :
    ∃ t : Spec (.of k) ⟶ U.toScheme, t ≫ U.ι ≫ b = 𝟙 _ ∧ OverIso (fiberObject (f ∣_ U) t) X := by
  obtain ⟨p,base,mem,model⟩ := m
  have inc : Set.range p ⊆ Set.range U.ι := by
    rintro _ ⟨x,rfl⟩
    have hx : p x ∈ U := (Subsingleton.elim x (IsLocalRing.closedPoint k)).symm ▸ mem
    exact ⟨⟨_,hx⟩,rfl⟩
  let t := IsOpenImmersion.lift U.ι p inc
  have eq : t ≫ U.ι = p := IsOpenImmersion.lift_fac _ _ _
  exact ⟨t,by rw [← Category.assoc,eq,base],(model.restrict t eq).iso⟩

/-- The model condition is tested at every original-field point of the open. -/
theorem connect {b : B ⟶ Spec (.of k)} {f : Y ⟶ B} {U : B.Opens}
    [IrreducibleSpace B] [IsLocallyNoetherian B] [LocallyOfFiniteType b]
    [QuasiCompact b] [IsSeparated b] [IsProper f]
    (sm : SmoothOfRelativeDimension 3 (f ∣_ U))
    (models : ∀ p : Spec (.of k) ⟶ B, p ≫ b = 𝟙 _ → p (IsLocalRing.closedPoint k) ∈ U →
      ∃ W : SchemeOverField k, Presented f p W ∧ (SmoothOfRelativeDimension 3 W.map → FanoMember W))
    {X Z : SchemeOverField k} (mx : Marked b f U X) (mz : Marked b f U Z) :
    DeformationEquivalent X Z := by
  obtain ⟨p,hp,ex⟩ := mx.lift
  obtain ⟨q,hq,ez⟩ := mz.lift
  letI : Nonempty U.toScheme := ⟨p (IsLocalRing.closedPoint k)⟩
  letI : IrreducibleSpace U.toScheme := U.ι.isOpenEmbedding.irreducibleSpace
  have allFano (t : Spec (.of k) ⟶ U.toScheme) (ht : t ≫ U.ι ≫ b = 𝟙 _) :
      FanoMember (fiberObject (f ∣_ U) t) := by
    obtain ⟨W,m,good⟩ := models (t ≫ U.ι) ((Category.assoc _ _ _).trans ht)
      (t (IsLocalRing.closedPoint k)).2
    have small := m.restrict t rfl
    apply (fano_iso_compatibility _ _ small.iso).2
    obtain ⟨a,sq⟩ := small
    exact good ((smoothOfRelativeDimension_isStableUnderBaseChange 3).of_isPullback sq sm)
  let D : FanoFamily U.toScheme (U.ι ≫ b) :=
    ⟨_,f ∣_ U,@SmoothOfRelativeDimension.smooth 3 _ _ _ sm,inferInstance,allFano⟩
  exact deformation_family_membership _ _ ⟨U.toScheme,U.ι ≫ b,D,p,q,
    inferInstance,inferInstance,inferInstance,inferInstance,hp,hq,ex,ez⟩

end FanoThreefolds.PanelF.SpecialFamilyComparison
