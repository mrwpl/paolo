import FanoThreefolds.NativeGenusTwelveConstructionContraction
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceChartRatio.PolynomialModel

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff coordinateProjMap
  integralGradedHom mapDomain_integralGradedHom_eq_top)
open Stacks.AlgebraicGeometry.ProjBaseChange (polynomialComparison)
open Stacks.ProjectiveSpaceChartRatio
universe u

namespace FanoThreefolds.PanelE.GenusTwelve
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local implicit_reducible] AlgebraicGeometry.projectiveSpaceAtUniverse

abbrev position (q : Column) := Grassmannian.pluckerIndexEquiv 4 7 q
abbrev QuotientChart (q : Column) : Scheme.{u} :=
  Spec (.of (MvPolynomial (ChartVars.{u} q) (ULift.{u} ℤ)))

variable (R : Type u) [CommRing R]

abbrev orderedProjection :=
  coordinateProjMap R orderedDimension (integralGradedHom R orderedDimension)
    (mapDomain_integralGradedHom_eq_top R orderedDimension)

/-- The ambient Grassmannian ideal, also over a parameter ring. -/
def ambientIdeal : (AlgebraicGeometry.Proj (polyGrading R orderedDimension)).IdealSheafData :=
  (Grassmannian.pluckerMap.{u} 4 7).ker.comap (orderedProjection R)

theorem ambientIdeal_eq (k : Type u) [Field k] :
    ambientIdeal k = grassmannianIdeal k := by
  unfold ambientIdeal grassmannianIdeal orderedProjection
  rw [← polynomialComparison_iso_hom_comp_coordinateProjMap k orderedDimension, Iso.inv_hom_id_assoc]

abbrev ambient := (ambientIdeal R).subscheme
abbrev embedding := (ambientIdeal R).subschemeι
abbrev base := embedding R ≫ projToSpecCoeff R orderedDimension

def toGrassmannian : ambient R ⟶ Grassmannian.scheme.{u} 4 7 :=
  IsClosedImmersion.lift (Grassmannian.pluckerMap.{u} 4 7)
    (embedding R ≫ orderedProjection R)
    ((Grassmannian.pluckerMap.{u} 4 7).ker.le_map_comap (orderedProjection R))

@[reassoc] theorem toGrassmannian_plucker :
    toGrassmannian R ≫ Grassmannian.pluckerMap 4 7 = embedding R ≫ orderedProjection R :=
  IsClosedImmersion.lift_fac _ _ _

theorem ambient_isPullback :
    IsPullback (embedding R) (toGrassmannian R) (orderedProjection R) (Grassmannian.pluckerMap 4 7) :=
  isPullback_of_isClosedImmersion _ _ _ _ (toGrassmannian_plucker R).symm
    (ambientIdeal R).ker_subschemeι.symm

variable {R} {T : Scheme.{u}}

theorem ambient_ext {a b : T ⟶ ambient R}
    (hs : a ≫ base R = b ≫ base R) (hg : a ≫ toGrassmannian R = b ≫ toGrassmannian R) : a = b := by
  apply (cancel_mono (embedding R)).mp
  apply hom_ext_polynomialModel
  · rw [Category.assoc, Category.assoc]
    exact hs
  · change (a ≫ embedding R) ≫ orderedProjection R = (b ≫ embedding R) ≫ orderedProjection R
    rw [Category.assoc, Category.assoc, ← toGrassmannian_plucker, ← Category.assoc, hg, Category.assoc]

variable (R) (q : Column)

abbrev ambientChart : (ambient R).Opens :=
  embedding R ⁻¹ᵁ Proj.basicOpen (polyGrading R orderedDimension) (X (position q))

theorem ambientChart_eq :
    ambientChart R q = toGrassmannian R ⁻¹ᵁ (Grassmannian.chart 4 7 q).opensRange := by
  rw [← Grassmannian.preimage_pluckerMap_basicOpen, ← Scheme.Hom.comp_preimage,
    toGrassmannian_plucker, Scheme.Hom.comp_preimage]
  exact congrArg (fun U => embedding R ⁻¹ᵁ U)
    (coordinateProjMap_preimage_basicOpen R orderedDimension (position q)).symm

/-- The full ordered Plücker chart is affine space over the given base. Both
the base morphism and the map to the integral Grassmannian are specified. -/
theorem exists_ambientChartIso :
    ∃ e : AffineSpace (ChartVars.{u} q) (Spec (.of R)) ≅ (ambientChart R q).toScheme,
      e.hom ≫ (ambientChart R q).ι ≫ base R =
        AffineSpace (ChartVars.{u} q) (Spec (.of R)) ↘ Spec (.of R) ∧
      e.hom ≫ (ambientChart R q).ι ≫ toGrassmannian R =
        AffineSpace.toSpecMvPoly (ChartVars.{u} q) (Spec (.of R)) ≫ Grassmannian.chart 4 7 q := by
  let S := Spec (.of R)
  let A := AffineSpace (ChartVars.{u} q) S
  let v : A ⟶ QuotientChart q := AffineSpace.toSpecMvPoly (ChartVars.{u} q) S
  let c := Grassmannian.chart 4 7 q
  let z := Grassmannian.pluckerSections (k := 4) (n := 7) q v
  have span : Ideal.span (Set.range z) = ⊤ :=
    Grassmannian.span_pluckerSections (k := 4) (n := 7) q v
  let s : A ⟶ S := A ↘ S
  let p := Proj.fromOfGlobalSections (polyGrading R orderedDimension)
    (eval₂Hom (baseRingHom s) z) (map_irrelevant_eval₂Hom_eq_top (baseRingHom s) z span)
  have square : p ≫ orderedProjection R = (v ≫ c) ≫ Grassmannian.pluckerMap 4 7 := by
    dsimp only [c]
    rw [Category.assoc, Grassmannian.chart_comp_pluckerMap, Grassmannian.comp_chartPluckerMap]
    exact fromOfGlobalSections_comp_coordinateProjMap (baseRingHom s) z span
  let P := ambient_isPullback R
  let f := P.lift p (v ≫ c) square
  have fg : f ≫ toGrassmannian R = v ≫ c := P.lift_snd _ _ _
  have fs : f ≫ base R = s := by
    rw [base, ← Category.assoc, show f ≫ embedding R = p from P.lift_fst _ _ _]
    exact (fromOfGlobalSections_comp_projToSpecCoeff (baseRingHom s) z span).trans
      (toSpecΓ_SpecMap_baseRingHom s)
  let U := ambientChart R q
  have inside : Set.range f ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    change f x ∈ ambientChart R q
    rw [ambientChart_eq]
    change (f ≫ toGrassmannian R) x ∈ Set.range c
    rw [fg]
    exact ⟨v x,rfl⟩
  let a : A ⟶ U.toScheme := IsOpenImmersion.lift U.ι f inside
  have af : a ≫ U.ι = f := IsOpenImmersion.lift_fac _ _ _
  have as : a ≫ U.ι ≫ base R = s := by rw [← Category.assoc,af,fs]
  have ag : a ≫ U.ι ≫ toGrassmannian R = v ≫ c := by rw [← Category.assoc,af,fg]
  have within : Set.range (U.ι ≫ toGrassmannian R) ⊆ Set.range c := by
    rintro _ ⟨x,rfl⟩
    have hx : U.ι x ∈ ambientChart R q := x.property
    rw [ambientChart_eq] at hx
    exact hx
  let r := IsOpenImmersion.lift c (U.ι ≫ toGrassmannian R) within
  have rc : r ≫ c = U.ι ≫ toGrassmannian R := IsOpenImmersion.lift_fac _ _ _
  let i : U.toScheme ⟶ A := pullback.lift (f := terminal.from S)
    (g := terminal.from (QuotientChart q)) (U.ι ≫ base R) r (Subsingleton.elim _ _)
  have isb : i ≫ s = U.ι ≫ base R := pullback.lift_fst _ _ _
  have iv : i ≫ v = r := pullback.lift_snd _ _ _
  have ai : a ≫ i = 𝟙 A := by
    apply pullback.hom_ext (f := terminal.from S) (g := terminal.from (QuotientChart q))
    · change (a ≫ i) ≫ s = 𝟙 A ≫ s
      rw [Category.assoc,isb,as,Category.id_comp]
    · change (a ≫ i) ≫ v = 𝟙 A ≫ v
      rw [Category.assoc,iv,Category.id_comp]
      apply (cancel_mono c).mp
      rw [Category.assoc,rc,ag]
  have ia : i ≫ a = 𝟙 U.toScheme := by
    apply (cancel_mono U.ι).mp
    rw [Category.id_comp]
    apply ambient_ext
    · rw [Category.assoc,Category.assoc,as,isb]
    · rw [Category.assoc,Category.assoc,ag,← Category.assoc,iv,rc]
  exact ⟨⟨a,i,ai,ia⟩,as,ag⟩

end
end FanoThreefolds.PanelE.GenusTwelve
