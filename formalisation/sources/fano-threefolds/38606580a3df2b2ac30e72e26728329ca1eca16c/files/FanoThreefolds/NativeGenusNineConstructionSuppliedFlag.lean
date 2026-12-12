import FanoThreefolds.NativeGenusNineConstructionJacobianCharts
import FanoThreefolds.NativeGenusNineConstructionCanonicalExponent
import FanoThreefolds.NativeGenusNineConstructionFlagDegree

open AlgebraicGeometry CategoryTheory
open Stacks.SheafOfModules (pullbackPicardHom pullbackPicardHom_comp_apply)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelE.API20261208.GenusEight (twistHom)
open FanoThreefolds.PanelE.API20261208.GenusEight.Frame

universe u
namespace FanoThreefolds.PanelE.GenusNine.LinearAmbient
open Transversal
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

noncomputable abbrev ambientEmbedding (k : Type u) [Field k] :=
  (lagrangianIdeal k).subschemeι ≫ inclusion k

theorem ambient_smooth14 : SmoothOfRelativeDimension 6 (ambientEmbedding k ≫ projToSpecCoeff k 14) := by
  simpa only [ambientEmbedding, Category.assoc, inclusion_over] using ambient_smooth_dimension k

theorem ambient_forms : hasForms (ambientEmbedding k) 6 := by
  have s : ambientEmbedding k ≫ projToSpecCoeff k 14 = Adjacent.base k := by
    rw [ambientEmbedding,Category.assoc,inclusion_over]
  unfold hasForms
  rw [s]
  obtain ⟨w⟩ := Adjacent.ambient_canonical (k := k)
  exact ⟨w ≪≫ (twistIsoOnSource (lagrangianIdeal k).subschemeι (-4)).symm⟩

theorem cutFamily_lift (L : Fin 3 → polyGrading k 13 1) :
    cutFamily (liftForm ∘ L) = sectionIdeal k L := by
  unfold cutFamily sectionIdeal
  congr 1
  apply congrArg iSup
  funext l
  exact liftForm_ideal (L l)

variable {X : Scheme.{u}} (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 13)) [IsClosedImmersion j]

/-- The final member has the ideal of the three given hyperplanes. Only
the changed hyperplane flag is required to have smooth intermediate members. -/
theorem supplied_flag (L : Fin 3 → polyGrading k 13 1) (ker : j.ker = sectionIdeal k L)
    (s : Smooth (j ≫ projToSpecCoeff k 13)) (dim : topologicalKrullDim X = 3) :
    ∃ (Y : Scheme.{u}) (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 13)) (e : X ≅ Y),
      IsClosedImmersion i ∧ SmoothFlag (ambientEmbedding k) 6 (i ≫ inclusion k) 3 ∧ e.hom ≫ i = j := by
  let rows := liftForm ∘ L
  have boundary : j.ker = cutFamily rows := ker.trans (cutFamily_lift L).symm
  obtain ⟨Y,i,ci,ki,flag⟩ := flag_exists_of_expected rows j boundary (d := 3) rfl s dim.le
  letI := ci
  let h := ki.trans boundary.symm
  exact ⟨Y,i,sameImageIso j i h,ci,flag,sameImageIso_fac j i h⟩

private theorem canonical_of_three_forms {Y : Scheme.{u}} (b : Y ⟶ Plane k)
    (s : Y ⟶ Spec (.of k)) (hs : b ≫ projToSpecCoeff k 14 = s) (h : hasForms b 3) :
    Nonempty (canonicalBundle s ≅ pol b (-1)) := by
  subst s
  obtain ⟨w⟩ := h
  have exponent : (2 : ℤ) - ((3 : ℕ) : ℤ) = -1 := by decide
  exact ⟨w ≪≫ eqToIso (congrArg (fun n : ℤ => pol b n) exponent)⟩

private theorem canonical_on_linear_section {Y : Scheme.{u}}
    (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 13)) (h : hasForms (i ≫ inclusion k) 3) :
    Nonempty (canonicalBundle (i ≫ projToSpecCoeff k 13) ≅ sectionTwist i (-1)) := by
  obtain ⟨w⟩ := canonical_of_three_forms (i ≫ inclusion k) (i ≫ projToSpecCoeff k 13)
    ((Category.assoc _ _ _).trans (congrArg (i ≫ ·) (inclusion_over k))) h
  exact ⟨w ≪≫ twistIsoOnSource i (-1)⟩

private theorem canonical_of_iso_over {Y : Scheme.{u}}
    (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 13)) (e : X ≅ Y) (tr : e.hom ≫ i = j)
    (w : canonicalBundle (i ≫ projToSpecCoeff k 13) ≅ sectionTwist i (-1)) :
    Nonempty (canonicalBundle (j ≫ projToSpecCoeff k 13) ≅ sectionTwist j (-1)) := by
  let q := i ≫ projToSpecCoeff k 13
  let p := j ≫ projToSpecCoeff k 13
  have sq : e.hom ≫ q = p ≫ 𝟙 _ := by rw [Category.comp_id, ← Category.assoc, tr]
  let d := Scheme.Hom.relativeDifferentialFormsMap e.hom q p (𝟙 _) sq 3
  letI : IsIso d := Scheme.Hom.isIso_relativeDifferentialFormsMap_of_etale e.hom q p (𝟙 _) sq 3
  exact ⟨(asIso d).symm ≪≫ (Scheme.Modules.pullback e.hom).mapIso w ≪≫
    (Scheme.Modules.pullbackComp e.hom i).app _ ≪≫ (Scheme.Modules.pullbackCongr tr).app _⟩

theorem supplied_geometry (L : Fin 3 → polyGrading k 13 1) (ker : j.ker = sectionIdeal k L)
    (s : Smooth (j ≫ projToSpecCoeff k 13)) (dim : topologicalKrullDim X = 3) :
    IsIntegral X ∧ Nonempty (canonicalBundle (j ≫ projToSpecCoeff k 13) ≅ sectionTwist j (-1)) ∧
      Function.Surjective (twistHom (j ≫ inclusion k)) := by
  obtain ⟨Y,i,e,ci,flag,tr⟩ := supplied_flag j L ker s dim
  letI := ci
  let ne : Nonempty X := not_isEmpty_iff.mp (fun h => by
    have b := (topologicalKrullDim_eq_bot_iff_isEmpty X).2 h
    rw [dim] at b
    exact WithBot.coe_ne_bot b)
  have ny := ne.map e.hom.base
  obtain ⟨integ,can⟩ := flag.integral_forms ambient_smooth14 (ambient_integral k) ambient_forms (by decide) ny
  letI := integ
  have tr14 : e.hom ≫ i ≫ inclusion k = j ≫ inclusion k := (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ inclusion k) tr)
  obtain ⟨w⟩ := canonical_on_linear_section i can
  refine ⟨IsIntegral.of_isIso e.inv, canonical_of_iso_over j i e tr w, ?_⟩
  intro z
  obtain ⟨a,ha⟩ := flag.picard_surjective ambient_smooth14 (ambient_integral k) ambient_forms
    (ambient_twist_surjective k) (by decide) ny (pullbackPicardHom e.inv z)
  refine ⟨a,?_⟩
  change pullbackPicardHom (j ≫ inclusion k) (Stacks.PicardUFD.twistPicardHom k 14 a) = z
  rw [← tr14,pullbackPicardHom_comp_apply]
  change pullbackPicardHom e.hom (twistHom (i ≫ inclusion k) a) = z
  rw [ha,← pullbackPicardHom_comp_apply,e.hom_inv_id,Stacks.SheafOfModules.pullbackPicardHom_id]
  rfl

end FanoThreefolds.PanelE.GenusNine.LinearAmbient
