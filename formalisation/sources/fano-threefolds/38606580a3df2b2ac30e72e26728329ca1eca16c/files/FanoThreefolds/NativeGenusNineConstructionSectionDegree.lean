import FanoThreefolds.NativeGenusNineConstructionSuppliedFlag

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open FanoThreefolds.PanelE.API20261208.GenusEight.Frame
universe u
namespace FanoThreefolds.PanelE.GenusNine.LinearAmbient
open Transversal
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
  MvPolynomial.gradedAlgebra ambientInv polInv
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

theorem dimension_six : topologicalKrullDim (lagrangianIdeal k).subscheme = 6 :=
  ambient_dimension_six k

noncomputable abbrev degree (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] :=
  power (ambientEmbedding k) 6 (dimension_six (k := k)).le

/-- Compare arbitrary smooth expected-dimensional linear sections with the
same ambient degree. The six-cut test and the supplied threefold share this
result without requiring smoothness of the given intermediate cuts. -/
theorem degree_on_section {Y : Scheme.{u}} {n d : ℕ} (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 13))
    [IsClosedImmersion j] (rows : Fin n → Lin k) (ker : j.ker = cutFamily rows) (count : d+n=6)
    (sm : Smooth (j ≫ projToSpecCoeff k 13)) (dim : topologicalKrullDim Y = d) :
    power (j ≫ inclusion k) d dim.le = degree k := by
  obtain ⟨Z,i,ci,hi,flag⟩ := flag_exists_of_expected rows j ker count sm dim.le
  letI := ci
  let h := hi.trans ker.symm
  let e := sameImageIso j i h
  have fac : e.hom ≫ i ≫ inclusion k = j ≫ inclusion k :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ inclusion k) (sameImageIso_fac j i h))
  have ne : Nonempty Y := not_isEmpty_iff.mp (fun h => by
    have b := (topologicalKrullDim_eq_bot_iff_isEmpty Y).2 h
    rw [dim] at b
    exact WithBot.coe_ne_bot b)
  have dz : 6-n=d := by omega
  rw [dz] at flag
  obtain ⟨hd,old⟩ := flag.degree ambient_smooth14 (ambient_integral k) ambient_forms
    (ne.map e.hom.base) (dimension_six (k := k)).le
  exact (PanelG.RegularCut.intersectionNumber_of_iso_over (projToSpecCoeff k 14) (i ≫ inclusion k)
    e (j ≫ inclusion k) fac d hd dim.le _).trans old

private theorem selfIntersection_congr_base {X : Scheme.{u}} {f g : X ⟶ Spec (.of k)}
    [IsProper f] [IsProper g] (h : f = g) (d : ℕ) (hd : topologicalKrullDim X ≤ d)
    (A : X.Modules) [AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A] :
    selfIntersectionNumber k f (𝟙 X) d hd A = selfIntersectionNumber k g (𝟙 X) d hd A := by
  subst g
  rfl

theorem supplied_hyperplane_degree {X : Scheme.{u}} (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 13))
    [IsClosedImmersion j] (L : Fin 3 → polyGrading k 13 1) (ker : j.ker = sectionIdeal k L)
    (sm : Smooth (j ≫ projToSpecCoeff k 13)) (dim : topologicalKrullDim X = 3) :
    letI := supplied_proper j
    selfIntersectionNumber k (j ≫ projToSpecCoeff k 13) (𝟙 X) 3 dim.le (sectionTwist j 1) = degree k := by
  let i := j ≫ inclusion k
  letI := supplied_proper j
  let eqn := degree_on_section j (liftForm ∘ L) (ker.trans (cutFamily_lift L).symm) rfl sm dim
  have comp := (PanelG.RegularCut.intersectionNumber_restricted_source (projToSpecCoeff k 14) i 3 dim.le
    (fun _ => twistingSheaf (polyGrading k 14) 1)).symm.trans eqn
  have tr : i ≫ projToSpecCoeff k 14 = j ≫ projToSpecCoeff k 13 := by
    rw [show i = j ≫ inclusion k from rfl, Category.assoc, inclusion_over]
  change selfIntersectionNumber k (i ≫ projToSpecCoeff k 14) (𝟙 X) 3 dim.le (pol i 1) = degree k at comp
  exact (intersectionNumber_eq_of_forall_iso k (j ≫ projToSpecCoeff k 13) (𝟙 X) 3 dim.le
    (fun _ => sectionTwist j 1) (fun _ => pol i 1) (fun _ => ⟨(twistIsoOnSource j 1).symm⟩)).trans
      ((selfIntersection_congr_base tr.symm 3 dim.le (pol i 1)).trans comp)

end FanoThreefolds.PanelE.GenusNine.LinearAmbient
