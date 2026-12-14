import FanoThreefolds.APIGenusThreeDeformationTarget
import FanoThreefolds.PanelEQuartic
import StacksFrontier.AlgebraicGeometry.CurveAffineOrHProjective.Witness

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
namespace FanoThreefolds.PanelE.API20261208
noncomputable section

variable {k : Type u} [Field k]

abbrev parameterLine (k : Type u) [Field k] := Spec (.of (Polynomial k))

def lineToField (k : Type u) [Field k] : parameterLine k ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k)))

def parameterValue (a : k) : Spec (.of k) ⟶ parameterLine k :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a))

theorem parameterValue_over (a : k) : parameterValue a ≫ lineToField k = 𝟙 _ := by
  rw [parameterValue, lineToField, ← Spec.map_comp, ← Spec.map_id, Spec.map_inj]
  ext c
  exact Polynomial.eval_C

theorem parameterValue_injective : Function.Injective (parameterValue (k := k)) := by
  intro a b h
  have e := ConcreteCategory.congr_hom (Spec.map_injective h) Polynomial.X
  simpa [Polynomial.evalRingHom] using e

theorem lineToField_smooth : Smooth (lineToField k) := by
  unfold lineToField
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact RingHom.smooth_algebraMap.mpr (show Algebra.Smooth k (Polynomial k) from
    ⟨inferInstance, inferInstance⟩)

theorem quarticMember_of_iso {X Z : Scheme.{u}} {s : X ⟶ Spec (.of k)}
    {g : Z ⟶ Spec (.of k)} (e : Z ≅ X) (triangle : e.hom ≫ s = g)
    (quartic : QuarticMember s) : QuarticMember g := by
  obtain ⟨j,F,closed,nz,ker,base⟩ := quartic
  letI : IsClosedImmersion j := closed
  exact ⟨e.hom ≫ j, F, inferInstance, nz, (Scheme.Hom.ker_comp_of_isIso _ _).trans ker,
    by rw [Category.assoc, base, triangle]⟩

theorem genusThreeMember_of_quartic [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [Smooth s] (quartic : QuarticMember s) : GenusThreeMember s := by
  obtain ⟨j,F,closed,nz,ker,rfl⟩ := quartic
  letI : IsClosedImmersion j := closed
  obtain ⟨v,sm,_,dim,_,_,_,_,_,_,_,ample,_,vol,_,_,rho,idx⟩ :=
    smoothQuarticThreefoldStatement_proved k X j F nz ker inferInstance
  exact ⟨v,sm,dim,ample,rho,idx,vol⟩

abbrev HasQuarticDeformation {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) : Prop :=
  ∃ (B Y : Scheme.{u}) (b : B ⟶ Spec (.of k)) (f : Y ⟶ B)
      (p₀ p₁ : Spec (.of k) ⟶ B),
      IsIntegral B ∧ ConnectedSpace B ∧ Smooth b ∧
      LocallyOfFiniteType b ∧ QuasiCompact b ∧ IsSeparated b ∧
      topologicalKrullDim B = 1 ∧ Smooth f ∧ IsProper f ∧
      p₀ ≫ b = 𝟙 (Spec (.of k)) ∧ p₁ ≫ b = 𝟙 (Spec (.of k)) ∧ p₀ ≠ p₁ ∧
      (∃ e : FamilyFiber f p₀ ≅ X, e.hom ≫ s = FamilyFiberMap f p₀) ∧
      QuarticMember (FamilyFiberMap f p₁) ∧
      ∀ p : Spec (.of k) ⟶ B, p ≫ b = 𝟙 (Spec (.of k)) →
        GenusThreeMember (FamilyFiberMap f p)

theorem quartic_constant_family [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (quartic : QuarticMember s) : HasQuarticDeformation s := by
  let b := lineToField k
  let f := pullback.snd s b
  letI : IsProper s :=
    isProper_of_isProjectiveMorphism s (inferInstance : IsProjectiveVariety k s).isProjective
  letI : Smooth b := lineToField_smooth
  letI : Smooth f := inferInstanceAs (Smooth (pullback.snd s b))
  have fiber (p : Spec (.of k) ⟶ parameterLine k) (hp : p ≫ b = 𝟙 _) :
      ∃ e : FamilyFiber f p ≅ X, e.hom ≫ s = FamilyFiberMap f p := by
    have sq := (IsPullback.of_hasPullback f p).paste_horiz (IsPullback.of_hasPullback s b)
    rw [hp] at sq
    have idSq : IsPullback (𝟙 X) s s (𝟙 _) := IsPullback.of_horiz_isIso ⟨by simp⟩
    exact ⟨sq.isoIsPullback _ _ idSq, sq.isoIsPullback_hom_snd _ _ idSq⟩
  let p₀ := parameterValue (0 : k)
  let p₁ := parameterValue (1 : k)
  have allQuartic (p : Spec (.of k) ⟶ parameterLine k) (hp : p ≫ b = 𝟙 _) :
      QuarticMember (FamilyFiberMap f p) := by
    obtain ⟨e,h⟩ := fiber p hp
    exact quarticMember_of_iso e h quartic
  exact ⟨parameterLine k, pullback s b, b, f, p₀, p₁, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstanceAs (QuasiCompact (Spec.map _)),
    inferInstanceAs (IsSeparated (Spec.map _)), topologicalKrullDim_specPolynomial k,
    inferInstance, inferInstanceAs (IsProper (pullback.snd s b)), parameterValue_over _,
    parameterValue_over _, fun eq => zero_ne_one (parameterValue_injective eq),
    fiber _ (parameterValue_over _), allQuartic _ (parameterValue_over _),
    fun p hp => @genusThreeMember_of_quartic k _ _ _ _ _ (inferInstanceAs (Smooth (pullback.snd f p)))
      (allQuartic p hp)⟩

end
end FanoThreefolds.PanelE.API20261208
