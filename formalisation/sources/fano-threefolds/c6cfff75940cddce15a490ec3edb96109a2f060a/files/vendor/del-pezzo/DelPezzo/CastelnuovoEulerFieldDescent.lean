import DelPezzo.CastelnuovoEulerSpecialization
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import StacksFrontier.AlgebraicGeometry.FieldExtensionDescent.InvertibleDescent
import StacksFrontier.AlgebraicGeometry.Limits.SmallDominantIndex

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.FieldExtensionDescent AlgebraicGeometry.ProperFlatFibreEulerCharacteristic

universe u

namespace DelPezzo

noncomputable section

/-- A line bundle attaining a specified pair of Euler characteristics after a field
extension gives a line bundle attaining the same pair over the algebraically closed
ground field. It spreads to a finitely generated coefficient algebra and specializes
at an actual ground-field point. -/
theorem hasEulerLineBundle_of_fieldExtension {P : ℤ → ℤ → Prop}
    (k K : Type u) [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [Smooth f] [IsProper f]
    (h : HasEulerLineBundle P (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k K))) f)) :
    HasEulerLineBundle P f := by
  let ρ := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let q := pullback.fst ρ f
  obtain ⟨L, hL, hP⟩ := h
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  letI : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  obtain ⟨i, N, hN, ⟨e⟩⟩ := exists_isInvertible_baseChangeDiagram_pullback_iso k K f L hL
  let A : Subalgebra k K := i.unop.1
  let b := Spec.map (CommRingCat.ofHom (algebraMap k A))
  let g := pullback.fst b f
  letI : SheafOfModules.IsInvertible (pullback b f).presheaf (pullback b f).ringCatSheaf.2 N := hN
  let μ : Spec (.of K) ⟶ Spec (.of A) := ((specLimitCone k K).cone.π.app i).left
  let p := (baseChangeLimitCone k K f).cone.π.app i
  have hK : IsPullback p q g μ :=
    (overPullback_map_isPullback f ((specLimitCone k K).cone.π.app i)).flip
  letI : Algebra.FiniteType k A := finiteType_coe k K i.unop
  letI : LocallyOfFiniteType b :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  obtain ⟨x, -, hx⟩ := (isClosed_univ (X := Spec (.of A))).exists_closed_singleton Set.univ_nonempty
  let σ := pointOfClosedPoint b x hx
  have hσ : σ ≫ b = 𝟙 _ := pointOfClosedPoint_comp b x hx
  have houter : IsPullback (𝟙 X) f f (σ ≫ b) := by
    rw [hσ]
    exact IsPullback.of_id_fst
  let hs := houter.of_right' (IsPullback.of_hasPullback b f).flip
  let a := ((IsPullback.of_hasPullback b f).flip).lift (𝟙 X) (f ≫ σ)
    (by rw [Category.id_comp, Category.assoc, hσ, Category.comp_id])
  have ha : IsPullback a f g σ := hs
  obtain ⟨hχ, hχO⟩ := lineBundleEulerValues_fieldValuedFibres_eq (k₁ := k) (k₂ := K) g σ a f ha μ p q hK N
  refine ⟨(Scheme.Modules.pullback a).obj N,
    @Stacks.InvertiblePullback.isInvertibleModule_schemeModulesPullback X (pullback b f) a N hN, ?_⟩
  exact (congrArg₂ P (hχ.trans (eulerSum_congr K q e.symm)) hχO).mpr hP

end

end DelPezzo
