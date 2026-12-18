import FanoThreefolds.PanelEResidualSmallAmpleChartGenerator
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.GradedForgetColimits
import StacksFrontier.AlgebraicGeometry.AffineQcohPushforward.Colimits

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace FanoThreefolds.PanelE.GenusSix.DirectionChart

private theorem biprod_app_bijective {X : Scheme.{u}} {M N P : X.Modules} (m : M ⟶ P)
    (n : N ⟶ P) (U : X.Opens) (bij : Function.Bijective (fun t : Γ(M,U) × Γ(N,U) =>
      m.app U t.1 + n.app U t.2)) : Function.Bijective ((biprod.desc m n).app U) := by
  let e : Γ(M ⊞ N,U) ≃ Γ(M,U) × Γ(N,U) := {
    toFun := fun x => (_root_.SheafOfModules.biprodFst M N (op U) x,
      _root_.SheafOfModules.biprodSnd M N (op U) x)
    invFun := fun t => _root_.SheafOfModules.biprodInl M N (op U) t.1 +
      _root_.SheafOfModules.biprodInr M N (op U) t.2
    left_inv := _root_.SheafOfModules.biprodSections_total M N (op U)
    right_inv := by
      rintro ⟨x,y⟩
      apply Prod.ext <;> simp only [map_add]
      · exact (congrArg₂ (fun a b : Γ(M,U) => a + b)
          (_root_.SheafOfModules.biprodFst_inl M N (op U) x)
          (_root_.SheafOfModules.biprodFst_inr M N (op U) y)).trans (add_zero x)
      · exact (congrArg₂ (fun a b : Γ(N,U) => a + b)
          (_root_.SheafOfModules.biprodSnd_inl M N (op U) x)
          (_root_.SheafOfModules.biprodSnd_inr M N (op U) y)).trans (zero_add y) }
  have val (x : Γ(M ⊞ N,U)) : (biprod.desc m n).app U x = m.app U (e x).1 + n.app U (e x).2 := by
    rw [biprod.desc_eq]
    rfl
  exact (congrArg Function.Bijective (funext val)).mpr (bij.comp e.bijective)

/-- Two columns give a global isomorphism of quasi-coherent sheaves when their
section coordinates give a bijection on each affine of a cover. -/
theorem isIso_biprodDesc_affine_cover {X : Scheme.{u}} {M N P : X.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] [P.IsQuasicoherent]
    (m : M ⟶ P) (n : N ⟶ P) {K : Type v} (V : K → X.Opens)
    (covers : ∀ x : X, ∃ i, x ∈ V i) (aff : ∀ i, IsAffineOpen (V i))
    (h : ∀ i, Function.Bijective (fun t : Γ(M,V i) × Γ(N,V i) =>
      m.app (V i) t.1 + n.app (V i) t.2)) : IsIso (biprod.desc m n) := by
  let : (M ⊞ N).IsQuasicoherent := Stacks.AlgebraicGeometry.QuasicoherentColimits.isQuasicoherent_of_isColimit
    (c := (BinaryBiproduct.bicone M N).toCocone) (by
      rintro ⟨a⟩
      cases a
      · exact (inferInstance : M.IsQuasicoherent)
      · exact (inferInstance : N.IsQuasicoherent)) (BinaryBiproduct.isColimit M N)
  exact smallAmple_isIso_of_affine_sections V covers aff _ (fun i => biprod_app_bijective m n _ (h i))

/-- Restriction between equal opens is bijective on sections of any sheaf. -/
theorem restriction_bijective_of_eq {X : Scheme.{u}} (M : X.Modules) {U V : X.Opens}
    (eq : V = U) : Function.Bijective (M.presheaf.map (homOfLE eq.ge).op) := by
  subst U
  change Function.Bijective (M.presheaf.map (𝟙 (op V)))
  rw [M.presheaf.map_id (op V)]
  exact Function.bijective_id

theorem bijective_of_chart_coordinates {A B C D : Type*} (e : A ≃ B) (f : B → C)
    (r : C → D) (ir : Function.Injective r)
    (h : Function.Bijective (fun x => r (f (e x)))) : Function.Bijective f := by
  constructor
  · intro x y eq
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    exact congrArg e (h.1 (congrArg r eq))
  · intro z
    obtain ⟨x, hx⟩ := h.2 (r z)
    exact ⟨e x, ir hx⟩

end FanoThreefolds.PanelE.GenusSix.DirectionChart
