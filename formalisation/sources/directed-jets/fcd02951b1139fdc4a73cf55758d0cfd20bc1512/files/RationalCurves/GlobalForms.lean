import RationalCurves.ProjectiveGenerators
import MiyaokaMori.AlgebraicGeometry.Modules.Basic.ModulesUnitHomTopSection

/-! Global sections of the twisted ambient kernel and their images in the
twisted cotangent sheaf. Surjectivity here is in module sheaves. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves.Projective
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

section General

variable {X : Scheme.{u}} {D G L : X.Modules} {r : ℕ}

theorem tensor_generates (L : X.Modules) [L.IsLineBundle]
    (u : 𝟙_ X.Modules ≅ D ⊗ L)
    (φ : Fin r → (D ⟶ G)) (hφ : Epi (biproduct.desc φ)) :
    Epi (biproduct.desc fun a => u.hom ≫ (MonoidalCategory.tensorRight L).map (φ a)) := by
  let F := MonoidalCategory.tensorRight L
  have : F.IsEquivalence := isEquivalence_tensorRight_of_isLineBundle L
  let ψ : Fin r → (𝟙_ X.Modules ⟶ F.obj G) := fun a => u.hom ≫ F.map (φ a)
  change Epi (biproduct.desc ψ)
  constructor
  intro W f g h
  rw [← cancel_epi (F.map (biproduct.desc φ))]
  refine (isColimitOfPreserves F (biproduct.isColimit (fun _ : Fin r => D))).hom_ext ?_
  rintro ⟨a⟩
  change F.map (biproduct.ι _ a) ≫ F.map (biproduct.desc φ) ≫ f =
    F.map (biproduct.ι _ a) ≫ F.map (biproduct.desc φ) ≫ g
  rw [← Category.assoc, ← Category.assoc, ← F.map_comp, biproduct.ι_desc]
  have h' := congrArg (fun t => biproduct.ι (fun _ : Fin r => 𝟙_ X.Modules) a ≫ t) h
  simpa only [biproduct.ι_desc_assoc, ψ, Category.assoc, cancel_epi] using h'

def twistedSection (u : 𝟙_ X.Modules ≅ D ⊗ L) (φ : D ⟶ G) :
    Γ(G ⊗ L, ⊤) :=
  unitHomEquivTop _ (u.hom ≫ (MonoidalCategory.tensorRight L).map φ)

theorem sections_generate [L.IsLineBundle] (u : 𝟙_ X.Modules ≅ D ⊗ L)
    (φ : Fin r → (D ⟶ G)) (hφ : Epi (biproduct.desc φ)) :
    Epi (biproduct.desc fun a =>
      (show 𝟙_ X.Modules ⟶ G ⊗ L from (unitHomEquivTop (G ⊗ L)).symm (twistedSection u (φ a)))) := by
  simp only [twistedSection, Equiv.symm_apply_apply]
  exact tensor_generates L u φ hφ
end General

variable {K : Type u} [Field K] {N : ℕ} {Y : Scheme.{u}}
  {q : Y ⟶ Spec (CommRingCat.of K)} {j : Y ⟶ ProjectiveSpace N K}
  {hj : j ≫ (ProjectiveSpace N K ↘ Spec (CommRingCat.of K)) = q}
  {V : Y.Modules} {i : V ⟶ dualSheaf (Omega q)}

def cancelTwist (K : Type u) [Field K] (N : ℕ) (n : ℤ) :
    𝟙_ (ProjectiveSpace N K).Modules ≅
    projectiveSpaceTwist K N (-n) ⊗ projectiveSpaceTwist K N n :=
  let L := projectiveSpaceTwist K N n
  (nonempty_tensorObj_dual_iso_tensorUnit L).some.symm ≪≫ β_ _ _ ≪≫
    MonoidalCategory.tensorIso (projectiveSpaceOverTwist_dual K N n).some (Iso.refl L)

variable (B : BoundedSystem q j hj i)

def BoundedSystem.omega (a : Fin B.count) :
    Γ(annihilator q j hj i ⊗ projectiveSpaceTwist K N B.δ, ⊤) :=
  twistedSection (cancelTwist K N B.δ) (B.forms a)

theorem BoundedSystem.omega_generates :
    Epi (biproduct.desc fun a =>
      (show 𝟙_ (ProjectiveSpace N K).Modules ⟶ annihilator q j hj i ⊗ projectiveSpaceTwist K N B.δ
        from (unitHomEquivTop _).symm (B.omega a))) :=
  sections_generate (cancelTwist K N B.δ) B.forms B.generates

def BoundedSystem.oneForm (a : Fin B.count) :
    Γ(Omega (ProjectiveSpace N K ↘ Spec (CommRingCat.of K)) ⊗
      projectiveSpaceTwist K N B.δ, ⊤) :=
  ((MonoidalCategory.tensorRight (projectiveSpaceTwist K N B.δ)).map
    (Pfaffian.generatorsMap _ q j hj i)).app ⊤ (B.omega a)

theorem BoundedSystem.image_formula (a : Fin B.count) :
    B.oneForm a = twistedSection (cancelTwist K N B.δ)
      (B.forms a ≫ Pfaffian.generatorsMap _ q j hj i) := by
  unfold oneForm omega twistedSection
  rw [Functor.map_comp, ← Category.assoc]
  rfl

end
end RationalCurves.Projective
