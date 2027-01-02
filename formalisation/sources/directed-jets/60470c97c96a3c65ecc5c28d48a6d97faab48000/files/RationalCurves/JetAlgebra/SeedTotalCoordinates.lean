import RationalCurves.JetAlgebra.GlobalConeCoefficients
import RationalCurves.SeedCoordinates
import MiyaokaMori.AlgebraicGeometry.Modules.Pullback.ConeMorphismScaleOfCoordinatesHelpers

/-! The actual pulled-back total-space seed has the original pulled-back
coordinate sections. This uses only the generic total-space and section
naturality identities, not an MMSetup or bend-and-break theorem. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MiyaokaMori.DualPullback
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

theorem totalSeedEntry {X Y : Scheme.{u}} (A : X.Modules) [A.IsLineBundle]
    (N : ℕ) (fs : Fin (N+1) → Γ(A,⊤)) (f : Y ⟶ X)
    (m : Over.mk f ⟶ Cone.tot A N)
    (hm : m.left = f ≫ (seedSection.totSection A N fs).1) (j : Fin (N+1)) :
    Cone.entry A f m j = sectionPullbackAlong f (fs j) := by
  let m0 : Over.mk (𝟙 X) ⟶ Cone.tot A N :=
    Over.homMk (seedSection.totSection A N fs).1 (seedSection.totSection A N fs).2
  let l : Over.mk f ⟶ Over.mk (𝟙 X) := Over.homMk f (Category.comp_id f)
  have em : l ≫ m0 = m := Over.OverMorphism.ext hm.symm
  have e0 : Cone.entry A (𝟙 X) m0 j = sectionPullbackAlong (𝟙 X) (fs j) :=
    (seedSection.totSection_coordinate (C := X) A N fs j m0 rfl).trans
      (Cone.id_transfer (X := X) A (fs j))
  have e := Scheme.totalSpaceHomEquiv_naturality_coordinate_of_eq (X := X)
    (fun _ : Fin (N+1) => A) (Over.mk (𝟙 X)) f f (Category.comp_id f) m0 j
  change Cone.entry A f (l ≫ m0) j =
    ((pullbackCongr (Category.comp_id f)).hom.app A).app ⊤
      (((pullbackComp f (𝟙 X)).hom.app A).app ⊤
        (sectionPullbackAlong f (Cone.entry A (𝟙 X) m0 j))) at e
  rw [e0] at e
  let Φ : Γ((Scheme.Modules.pullback (f ≫ 𝟙 X)).obj A,⊤) →
      Γ((Scheme.Modules.pullback f).obj A,⊤) :=
    ((pullbackCongr (Category.comp_id f)).hom.app A).app ⊤
  have e1 := sectionPullbackAlong_comp (M := A) f (𝟙 X) (fs j)
  have e2 := sectionPullbackAlong_congr (M := A) (Category.comp_id f) (fs j)
  rw [← em]
  exact e.trans ((congrArg Φ e1).trans e2)

variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)

def fullSeedToTotal : Over.mk f ⟶ Cone.tot (fullConeLine X) (fullJetData X).N :=
  Over.homMk (f ≫ (seedSection.totSection (fullConeLine X) (fullJetData X).N
    (Cone.coordinate (fullJetData X).e)).1)
    (by
      rw [Category.assoc, (seedSection.totSection (fullConeLine X) (fullJetData X).N
        (Cone.coordinate (fullJetData X).e)).2, Category.comp_id]
      rfl)

theorem fullConeTuple_toTotal :
    Cone.tuple (fullJetData X).equations ≫ Cone.inclusion (fullJetData X).equations =
      (seedSection.totSection (fullConeLine X) (fullJetData X).N
        (Cone.coordinate (fullJetData X).e)).1 := by
  rw [← Cone.seed_tuple, Category.assoc]
  exact Cone.seed_tot (fullJetData X).equations

theorem fullSeedToTotal_left :
    (fullSeedToTotal X C f).left =
      (f ≫ Cone.tuple (fullJetData X).equations) ≫ Cone.inclusion (fullJetData X).equations := by
  rw [Category.assoc, fullConeTuple_toTotal]
  rfl

theorem fullSeedToTotal_entry (j : Fin ((fullJetData X).N+1)) :
    Cone.entry (fullConeLine X) f (fullSeedToTotal X C f) j = fullSeedCoordinate X C f j :=
  totalSeedEntry (fullConeLine X) (fullJetData X).N (Cone.coordinate (fullJetData X).e)
    f (fullSeedToTotal X C f) rfl j

end
end RationalCurves.JetAlgebra
