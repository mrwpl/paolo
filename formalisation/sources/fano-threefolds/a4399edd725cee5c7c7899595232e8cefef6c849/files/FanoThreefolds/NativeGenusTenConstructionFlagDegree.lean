import FanoThreefolds.NativeGenusTenConstructionFlagIntegral
import FanoThreefolds.NativeGenusTenConstructionSliceScheme

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open FanoThreefolds.PanelG.RegularCut
universe u
namespace FanoThreefolds.PanelE.GenusTen.Adjoint
noncomputable section
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
  cutBaseInvertible cutTwistInvertible MvPolynomial.gradedAlgebra FanoThreefolds.recognitionDivisorInvertible
variable {k : Type u} [Field k] {X : Scheme.{u}} (j : X ⟶ Plane k) [IsClosedImmersion j]

abbrev power {Z : Scheme.{u}} (i : Z ⟶ Plane k) [IsClosedImmersion i] (n : ℕ)
    (hd : topologicalKrullDim Z ≤ n) : ℤ :=
  intersectionNumber k (projToSpecCoeff k 13) i n hd (fun _ => twistingSheaf (polyGrading k 13) 1)

theorem SmoothFlag.degree {G : Scheme.{u}} {b : G ⟶ Plane k} [IsClosedImmersion b] {n d : ℕ}
    {Z : Scheme.{u}} {i : Z ⟶ Plane k} (flag : SmoothFlag b n i d)
    (sm : SmoothOfRelativeDimension n (b ≫ projToSpecCoeff k 13)) (integ : IsIntegral G)
    (nonempty : Nonempty Z) (dim : topologicalKrullDim G ≤ n) :
    ∃ hd : topologicalKrullDim Z ≤ d, @power k _ Z i flag.closed d hd = power b n dim := by
  induction flag with
  | base => exact ⟨dim, rfl⟩
  | @cut Y f d prev l smooth ih =>
    let D := stepIdeal f l
    letI : Nonempty D.subscheme := nonempty
    have nY : Nonempty Y := nonempty.map D.subschemeι.base
    letI : IsClosedImmersion f := prev.closed
    letI : IsIntegral Y := prev.integral sm integ (by omega) nY
    letI := prev.smoothDim sm
    letI := smooth
    obtain ⟨dy,he⟩ := ih nY
    obtain ⟨hD,step⟩ := projectiveRegularCut_degree_step f ⟨1,l⟩ (step_regular f l d) d dy
    have transport (D' : Y.IdealSheafData) (rel : D' = cutIdeal f ⟨1,l⟩) :
        ∃ dz : topologicalKrullDim D'.subscheme ≤ d, power (D'.subschemeι ≫ f) d dz = power f (d+1) dy := by
      subst D'
      refine ⟨hD,?_⟩
      simpa only [Nat.cast_one, one_mul] using step
    obtain ⟨dz,hz⟩ := transport D (cutIdeal_eq_comap f ⟨1,l⟩).symm
    exact ⟨dz,hz.trans he⟩

variable [IsAlgClosed k] [CharZero k]

/-- The changed flag ends in the given subscheme up to an isomorphism
commuting with both embeddings into the same projective space. -/
theorem section_flag_iso {d n : ℕ} (L : Fin n → Lin k) (ker : j.ker = cut L) (count : d+n=5)
    (sm : Smooth (j ≫ projToSpecCoeff k 13)) (dim : topologicalKrullDim X ≤ d) :
    ∃ (Z : Scheme.{u}) (i : Z ⟶ Plane k) (e : X ≅ Z),
      IsClosedImmersion i ∧ SmoothFlag (embedding k) 5 i d ∧ e.hom ≫ i = j := by
  obtain ⟨Z,i,ci,hi,flag⟩ := supplied_flag L j ker count sm dim
  letI := ci
  have h : i.ker = j.ker := hi.trans ker.symm
  let m : X ⟶ Z := IsClosedImmersion.lift i j h.le
  letI : IsIso m := IsClosedImmersion.isIso_lift i j h
  let e : X ≅ Z := asIso m
  have overImage : e.hom ≫ i = j := IsClosedImmersion.lift_fac i j h.le
  exact ⟨Z, i, e, ci, flag, overImage⟩

theorem supplied_integral (L : Fin 2 → Lin k) (ker : j.ker = sectionIdeal L)
    (sm : Smooth (j ≫ projToSpecCoeff k 13)) (dim : topologicalKrullDim X = 3) : IsIntegral X := by
  obtain ⟨Z, i, e, _, flag, _⟩ := section_flag_iso j L ker (d := 3) rfl sm dim.le
  have nx : Nonempty X := not_isEmpty_iff.mp (fun hh => by
    have b := (topologicalKrullDim_eq_bot_iff_isEmpty X).2 hh
    rw [dim] at b
    exact WithBot.coe_ne_bot b)
  letI : IsIntegral Z := flag.integral (ambient_smooth_dimension k) (ambient_integral k)
    (by decide) (nx.map e.hom.base)
  exact IsIntegral.of_isIso e.inv

theorem degree_on_section {d n : ℕ} (L : Fin n → Lin k) (ker : j.ker = cut L) (count : d+n=5)
    (sm : Smooth (j ≫ projToSpecCoeff k 13)) (dim : topologicalKrullDim X = d) :
    power j d dim.le = power (embedding k) 5 (ambient_dimension k).le := by
  obtain ⟨Z, i, e, ci, flag, overImage⟩ := section_flag_iso j L ker count sm dim.le
  letI := ci
  have nx : Nonempty X := not_isEmpty_iff.mp (fun hh => by
    have b := (topologicalKrullDim_eq_bot_iff_isEmpty X).2 hh
    rw [dim] at b
    exact WithBot.coe_ne_bot b)
  obtain ⟨dz,hz⟩ := flag.degree (ambient_smooth_dimension k) (ambient_integral k)
    (nx.map e.hom.base) (ambient_dimension k).le
  exact (intersectionNumber_of_iso_over (projToSpecCoeff k 13) i e j overImage d dz dim.le
    (fun _ : Fin d => twistingSheaf (polyGrading k 13) 1)).trans hz

/-- The same fivefold degree is measured by the smooth test slice and by
any smooth section of the expected dimension. -/
theorem ambient_degree_eighteen :
    power (embedding k) 5 (ambient_dimension k).le = 18 := by
  obtain ⟨sm, dim⟩ := Slice.smooth_test_slice k
  exact (degree_on_section (Slice.inclusion k) (Slice.rows k) (Slice.slice_kernel k) rfl sm dim).symm.trans
    (Slice.test_intersection_eighteen k dim.le _)

theorem supplied_hyperplane_degree (L : Fin 2 → Lin k) (ker : j.ker = sectionIdeal L)
    (sm : Smooth (j ≫ projToSpecCoeff k 13)) (dim : topologicalKrullDim X = 3) :
    letI : IsProper (j ≫ projToSpecCoeff k 13) := inferInstance
    selfIntersectionNumber k (j ≫ projToSpecCoeff k 13) (𝟙 X) 3 dim.le (cutTwist j 1) = 18 :=
  (intersectionNumber_restricted_source (projToSpecCoeff k 13) j 3 dim.le
    (fun _ => twistingSheaf (polyGrading k 13) 1)).symm.trans
    ((degree_on_section j L ker rfl sm dim).trans ambient_degree_eighteen)

/-- Numerical self-intersection on the original supplied scheme over its given
structure morphism. No smoothness of either individual hyperplane is assumed. -/
theorem supplied_hyperplane_degree_over (L : Fin 2 → Lin k) (ker : j.ker = sectionIdeal L)
    (s : X ⟶ Spec (.of k)) (hbase : j ≫ projToSpecCoeff k 13 = s) (sm : Smooth s)
    (dim : topologicalKrullDim X = 3) :
    letI : IsProper s := hbase ▸ (inferInstance : IsProper (j ≫ projToSpecCoeff k 13))
    selfIntersectionNumber k s (𝟙 X) 3 dim.le (cutTwist j 1) = 18 := by
  subst s
  exact supplied_hyperplane_degree j L ker sm dim

end
end FanoThreefolds.PanelE.GenusTen.Adjoint
