import FanoThreefolds.NativeGenusSevenConstructionPositiveComponent
import StacksFrontier.AlgebraicGeometry.GrassmannianScheme.Proper
import StacksFrontier.AlgebraicGeometry.ProjCoherentCohomologyFinite.Basic
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
universe u
namespace FanoThreefolds.PanelE.GenusSeven.Orthogonal
noncomputable section
variable (k : Type u) [Field k]

theorem isClosedImmersion_spinorToGrassmannian : IsClosedImmersion (spinorToGrassmannian k) := by
  let s := (Grassmannian.schemeOver.over 5 10 (Spec (.of k))).hom
  letI : IsProper s := Grassmannian.isProper_schemeOver 5 10 _
  letI : IsProper (projToSpecCoeff k 15) := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 15
  letI : IsProper (spinorToGrassmannian k ≫ s) := by
    change IsProper (spinorToGrassmannian k ≫ (Grassmannian.schemeOver.over 5 10 (Spec (.of k))).hom)
    rw [spinorToGrassmannian_over]
    infer_instance
  exact (IsClosedImmersion.iff_isProper_and_mono _).2
    ⟨IsProper.of_comp _ s,spinorToGrassmannian_mono k⟩

/-- Transport a factorization over the Grassmannian along its specified
source isomorphism, keeping the test scheme arbitrary. -/
theorem factors_over_iso_iff {X Y G T : Scheme.{u}} (e : X ≅ Y)
    (i : Y ⟶ G) (σ : X ⟶ G) (triangle : e.hom ≫ i = σ) (p : T ⟶ G) :
    (∃ q : T ⟶ Y, q ≫ i = p) ↔ ∃ g : T ⟶ X, g ≫ σ = p := by
  have reverseTriangle : e.inv ≫ σ = i :=
    (congrArg (e.inv ≫ ·) triangle.symm).trans
      ((Category.assoc e.inv e.hom i).symm.trans
        ((congrArg (· ≫ i) e.inv_hom_id).trans (Category.id_comp i)))
  constructor
  · rintro ⟨q,hq⟩
    exact ⟨q ≫ e.inv,(Category.assoc q e.inv σ).trans ((congrArg (q ≫ ·) reverseTriangle).trans hq)⟩
  · rintro ⟨g,hg⟩
    exact ⟨g ≫ e.hom,(Category.assoc g e.hom i).trans ((congrArg (g ≫ ·) triangle).trans hg)⟩

/-- The actual Cartan scheme is isomorphic over the native Grassmannian to a
closed subscheme. Its functor of points is specified intrinsically by the split
form and the even transversal charts, including for nonreduced test schemes. -/
theorem exists_even_orthogonal_closed_subscheme :
    ∃ (J : (Grassmannian.schemeOver 5 10 (Spec (.of k))).IdealSheafData)
      (e : (spinorIdeal k).subscheme ≅ J.subscheme),
      e.hom ≫ J.subschemeι = spinorToGrassmannian k ∧
      ∀ (T : Scheme.{u}) (p : T ⟶ Grassmannian.schemeOver 5 10 (Spec (.of k))),
      IsEvenIsotropicFamily p ↔ ∃ q : T ⟶ J.subscheme, q ≫ J.subschemeι = p := by
  let σ := spinorToGrassmannian k
  letI : IsClosedImmersion σ := isClosedImmersion_spinorToGrassmannian k
  let e := asIso σ.toImage
  have fac : e.hom ≫ σ.ker.subschemeι = σ := σ.toImage_imageι
  refine ⟨σ.ker,e,fac,?_⟩
  intro T p
  have transport := factors_over_iso_iff e σ.ker.subschemeι σ fac p
  constructor
  · intro h
    obtain ⟨g,hg,_⟩ := (evenIsotropicFamily_iff_existsUnique_spinor p).1 h
    exact transport.mpr ⟨g,hg⟩
  · intro lift
    obtain ⟨g,hg⟩ := transport.mp lift
    exact hg ▸ evenIsotropicFamily_of_spinor g

end
end FanoThreefolds.PanelE.GenusSeven.Orthogonal
