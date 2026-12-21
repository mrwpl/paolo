import FanoThreefolds.CubicProposal
import StacksFrontier.AlgebraicGeometry.DeRham.Complex.BaseChange
import StacksFrontier.AlgebraicGeometry.Chow.BivariantLemmas.VirtualNormalBundleBaseChange
import StacksFrontier.AlgebraicGeometry.InvertibleRankOneScheme.Basic

open AlgebraicGeometry CategoryTheory

noncomputable section
namespace FanoThreefolds.PanelE
universe u

/-- Changing the original projective presentation by an over-field isomorphism
preserves the dual of the third relative differential forms themselves. -/
def pointBase_anticanonicalIso {k : Type u} [Field k] {X Y : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (t : Y ⟶ Spec (.of k))
    [inv : Stacks.Ample.IsInvertibleModule Y (canonicalBundle t)]
    (f : X ≅ Y) (w : f.hom ≫ t = s) :
    (Scheme.Modules.pullback f.hom).obj (sheafDual (canonicalBundle t)) ≅
      sheafDual (canonicalBundle s) := by
  have comm : f.hom ≫ t = s ≫ 𝟙 _ := by simpa using w
  let q := Scheme.Hom.relativeDifferentialFormsMap f.hom t s (𝟙 _) comm 3
  have qIso : IsIso q := Scheme.Hom.isIso_relativeDifferentialFormsMap_of_etale f.hom t s (𝟙 _) comm 3
  letI := Stacks.InvertibleRankOneScheme.isFiniteLocallyFreeOfRank_one_of_isInvertibleModule Y (canonicalBundle t)
  let dualMap := Stacks.Chow.pullbackDualMap f.hom (canonicalBundle t)
  have isDual : IsIso dualMap := Stacks.Chow.pullbackDualMap_isIso f.hom (canonicalBundle t)
    (AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree (canonicalBundle t) 1)
  let e := @asIso _ _ _ _ dualMap isDual
  let w := @asIso _ _ _ _ q qIso
  exact e ≪≫ ((Stacks.AlgebraicGeometry.ReflexiveModules.dualFunctor X).mapIso w.op).symm

end FanoThreefolds.PanelE
