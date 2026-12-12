import FanoThreefolds.NativeGenusSevenConstructionFamilySeparation

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.ProjectiveChart
universe u
namespace FanoThreefolds.PanelE.GenusSeven.Orthogonal
open Spinor
noncomputable section
variable {k : Type u} [Field k] {T : Scheme.{u}}

/-- A family of split maximal isotropic five-planes in the even part of the
native quotient Grassmannian. The condition uses the split quadratic form on
the actual normalized rank-five matrix, in the even transversal charts. -/
def IsEvenIsotropicFamily (p : T ⟶ Grassmannian.schemeOver 5 10 (Spec (.of k))) : Prop :=
  ∀ x : T, ∃ U : T.Opens, x ∈ U ∧ ∃ (j : Fin 16) (v : U.toScheme ⟶ QuotientChart (evenMask j)),
    TotallyIsotropic (familyMatrix (evenMask j) v) ∧
    U.ι ≫ p = intoGrassmannianOver (U.ι ≫ p ≫ (Grassmannian.schemeOver.over 5 10 (Spec (.of k))).hom)
      (evenMask j) v

/-- Every morphism into the ten Cartan quadrics gives an even maximal
isotropic family over the same field. -/
theorem evenIsotropicFamily_of_spinor (g : T ⟶ (spinorIdeal k).subscheme) :
    IsEvenIsotropicFamily (g ≫ spinorToGrassmannian k) := by
  intro x
  let S := (spinorIdeal k).subscheme
  let i := (spinorIdeal k).subschemeι
  have hx : g x ∈ (⨆ j, subschemeChart i j) :=
    (iSup_subschemeChart_eq_top i).symm ▸ (show g x ∈ (⊤ : S.Opens) from trivial)
  obtain ⟨j,hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  let U := g ⁻¹ᵁ subschemeChart i j
  let l := U.ι ≫ g
  have cover : ⊤ ≤ l ⁻¹ᵁ subschemeChart i j := fun y _ => y.property
  let a := (l.appLE (subschemeChart i j) ⊤ cover).hom ∘ parameters j (schemeCoordinates k j)
  refine ⟨U,hj,j,graphChart (evenMask j) a,?_,?_⟩
  · rw [graphChart_matrix]
    exact graph_isotropic _ _
  · have fac := spinorToGrassmannian_on_chart l j cover
    simpa only [l,Category.assoc,spinorToGrassmannian_over] using fac

/-- The literal half-spin Cartan scheme represents the even isotropic
Grassmannian subfunctor on arbitrary schemes. The lifts are unique over the
native Grassmannian, and hence over its given base field. -/
theorem evenIsotropicFamily_iff_existsUnique_spinor
    (p : T ⟶ Grassmannian.schemeOver 5 10 (Spec (.of k))) :
    IsEvenIsotropicFamily p ↔
      ∃! g : T ⟶ (spinorIdeal k).subscheme, g ≫ spinorToGrassmannian k = p := by
  classical
  let σ := spinorToGrassmannian k
  letI : Mono σ := spinorToGrassmannian_mono k
  constructor
  · intro hp
    choose V mem j v iso eqn using hp
    have lifts (x : T) : ∃ g : (V x).toScheme ⟶ (spinorIdeal k).subscheme,
        g ≫ σ = (V x).ι ≫ p := by
      obtain ⟨g,hg,_,_⟩ := lift_even_isotropic ((V x).ι ≫ p ≫
        (Grassmannian.schemeOver.over 5 10 (Spec (.of k))).hom) (j x) (v x) (iso x)
      exact ⟨g,hg.trans (eqn x).symm⟩
    choose g hg using lifts
    have cover : iSup V = ⊤ := eq_top_iff.mpr (fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x,mem x⟩)
    let C := T.openCoverOfIsOpenCover V cover
    have compatible (x y : T) :
        pullback.fst (V x).ι (V y).ι ≫ g x = pullback.snd (V x).ι (V y).ι ≫ g y := by
      apply (cancel_mono σ).mp
      let a := pullback.fst (V x).ι (V y).ι
      let b := pullback.snd (V x).ι (V y).ι
      have meet : a ≫ (V x).ι = b ≫ (V y).ι := pullback.condition
      calc
        (a ≫ g x) ≫ σ = a ≫ (V x).ι ≫ p :=
          (Category.assoc a (g x) σ).trans (congrArg (a ≫ ·) (hg x))
        _ = (a ≫ (V x).ι) ≫ p := (Category.assoc _ _ _).symm
        _ = (b ≫ (V y).ι) ≫ p := congrArg (· ≫ p) meet
        _ = b ≫ (V y).ι ≫ p := Category.assoc _ _ _
        _ = (b ≫ g y) ≫ σ :=
          (congrArg (b ≫ ·) (hg y).symm).trans (Category.assoc b (g y) σ).symm
    let h := C.glueMorphisms g compatible
    have glued (x : T) : (V x).ι ≫ h = g x := C.ι_glueMorphisms g compatible x
    have fac : h ≫ σ = p := by
      apply C.hom_ext
      intro x
      exact (Category.assoc (V x).ι h σ).symm.trans ((congrArg (· ≫ σ) (glued x)).trans (hg x))
    refine ⟨h,fac,?_⟩
    intro g' hg'
    exact (cancel_mono σ).mp (hg'.trans fac.symm)
  · rintro ⟨g,hg,_⟩
    exact hg ▸ evenIsotropicFamily_of_spinor g

end
end FanoThreefolds.PanelE.GenusSeven.Orthogonal
