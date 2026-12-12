import FanoThreefolds.NativeGenusSevenConstructionAmbient
import FanoThreefolds.NativeGenusSevenConstructionPentagonDegree
import FanoThreefolds.APIGenusEightConstructionUnit33
import FanoThreefolds.PanelGRegularCutNumerics
import FanoThreefolds.PanelGIntersectionRestriction

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open FanoThreefolds.PanelG.RegularCut
universe u
namespace FanoThreefolds.PanelE.GenusSeven.Flag
noncomputable section
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
  cutBaseInvertible cutTwistInvertible MvPolynomial.gradedAlgebra FanoThreefolds.recognitionDivisorInvertible
variable {k : Type u} [Field k] {X : Scheme.{u}} (j : X ⟶ Plane k) [IsClosedImmersion j]

theorem hyperplane_ample : Scheme.Modules.IsAmple X (cutTwist j 1) :=
  isAmple_pullback_of_isFinite j _ ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple _ _).2
    (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k 15))

theorem step_regular [IsIntegral X] (l : Lin k) (d : ℕ) [Nonempty (stepIdeal j l).subscheme]
    [SmoothOfRelativeDimension (d+1) (j ≫ projToSpecCoeff k 15)]
    [SmoothOfRelativeDimension d ((stepIdeal j l).subschemeι ≫ j ≫ projToSpecCoeff k 15)] :
    IsRegularSection _ _ (cutSection j ⟨1,l⟩) := by
  let D := stepIdeal j l
  have different : topologicalKrullDim D.subscheme ≠ topologicalKrullDim X := by
    rw [topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field d
      (D.subschemeι ≫ j ≫ projToSpecCoeff k 15),
      topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field (d+1) (j ≫ projToSpecCoeff k 15)]
    exact_mod_cast (show d ≠ d+1 by omega)
  apply isRegularSection_of_eval_top_ne_zero
  intro z
  have eqn : cutIdeal j ⟨1,l⟩ = D := cutIdeal_eq_comap j ⟨1,l⟩
  have bot : D = ⊥ := by
    rw [← eqn]
    change zeroScheme X (cutTwist j 1) ((cutSection j ⟨1,l⟩).eval (op ⊤)) = ⊥
    rw [z]; exact zeroScheme_zero _ _
  letI : IsIso D.subschemeι := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr
    ((Scheme.IdealSheafData.ker_subschemeι D).trans bot)
  exact different (IsHomeomorph.topologicalKrullDim_eq _ (Scheme.homeoOfIso (asIso D.subschemeι)).isHomeomorph)

theorem step_integral [IsIntegral X] (l : Lin k) (d : ℕ) (hd : 1 ≤ d)
    [Nonempty (stepIdeal j l).subscheme]
    [SmoothOfRelativeDimension (d+1) (j ≫ projToSpecCoeff k 15)]
    [SmoothOfRelativeDimension d ((stepIdeal j l).subschemeι ≫ j ≫ projToSpecCoeff k 15)] :
    IsIntegral (stepIdeal j l).subscheme := by
  let p := j ≫ projToSpecCoeff k 15
  let q := (stepIdeal j l).subschemeι ≫ p
  letI : IsProper p := inferInstanceAs (IsProper (j ≫ projToSpecCoeff k 15))
  letI := SmoothOfRelativeDimension.smooth (d+1) p
  have qSmooth : Smooth q := SmoothOfRelativeDimension.smooth d q
  have depth (x : X) (hx : IsClosed ({x} : Set X)) :
      (2 : ℕ∞) ≤ Module.depth (X.presheaf.stalk x) (IsLocalRing.maximalIdeal _) (X.presheaf.stalk x) := by
    letI := isRegularLocalRing_stalk_of_smooth_over_field p x
    have eqn := (IsRegularLocalRing.isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay
      (X.presheaf.stalk x)).2
    change ((Module.depth (X.presheaf.stalk x) (IsLocalRing.maximalIdeal _) (X.presheaf.stalk x) : ℕ∞) :
      WithBot ℕ∞) = _ at eqn
    apply WithBot.coe_le_coe.mp
    rw [eqn, ← topologicalKrullDimAt_eq_krullDimOfRing_stalk k X p x hx,
      topologicalKrullDimAt_eq_of_smoothOfRelativeDimension_over_field (d+1) p]
    exact_mod_cast (show 2 ≤ d+1 by omega)
  have con : ConnectedSpace (cutIdeal j ⟨1,l⟩).subscheme :=
    Stacks.AmpleSectionConnected.connectedSpace_zeroScheme_of_isAmple k p (cutTwist j 1)
      (inst := cutTwistInvertible j 1) (hyperplane_ample j) (cutSection j ⟨1,l⟩) (step_regular j l d) depth
  have eqn : cutIdeal j ⟨1,l⟩ = stepIdeal j l := cutIdeal_eq_comap j ⟨1,l⟩
  have connected : ConnectedSpace (stepIdeal j l).subscheme :=
    (congrArg (fun D : X.IdealSheafData => ConnectedSpace D.subscheme) eqn).mp con
  exact @Stacks.Chow.isIntegral_of_connectedSpace_of_smooth k _ (stepIdeal j l).subscheme q
    qSmooth connected

theorem SmoothFlag.integral {G : Scheme.{u}} {b : G ⟶ Plane k} [IsClosedImmersion b] {r d : ℕ}
    {Y : Scheme.{u}} {i : Y ⟶ Plane k} (flag : SmoothFlag b r i d)
    (sm : SmoothOfRelativeDimension r (b ≫ projToSpecCoeff k 15)) (integ : IsIntegral G) :
    1 ≤ d → Nonempty Y → IsIntegral Y := by
  induction flag with
  | base => exact fun _ _ => integ
  | @cut Z f d prev l news ih =>
    intro pos ne
    letI := ne
    letI : Nonempty Z := ne.map (stepIdeal f l).subschemeι.base
    letI : IsClosedImmersion f := prev.closed
    letI : IsIntegral Z := ih (by omega) ‹Nonempty Z›
    letI := prev.smoothDim sm
    letI := news
    exact step_integral f l d pos

abbrev power {Z : Scheme.{u}} (i : Z ⟶ Plane k) [IsClosedImmersion i] (n : ℕ)
    (hd : topologicalKrullDim Z ≤ n) : ℤ :=
  intersectionNumber k (projToSpecCoeff k 15) i n hd (fun _ => twistingSheaf (polyGrading k 15) 1)

theorem SmoothFlag.degree {G : Scheme.{u}} {b : G ⟶ Plane k} [IsClosedImmersion b] {n d : ℕ}
    {Z : Scheme.{u}} {i : Z ⟶ Plane k} (flag : SmoothFlag b n i d)
    (sm : SmoothOfRelativeDimension n (b ≫ projToSpecCoeff k 15)) (integ : IsIntegral G)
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

theorem degree_on_section {d n : ℕ} (L : Fin n → Lin k) (ker : j.ker = cut L) (count : d+n=10)
    (sm : Smooth (j ≫ projToSpecCoeff k 15)) (dim : topologicalKrullDim X = d) :
    power j d dim.le = power (Spinor.embedding k) 10 (Spinor.ambient_dimension k).le := by
  obtain ⟨Z,i,ci,hi,flag⟩ := supplied_flag L j ker count sm dim.le
  letI := ci
  have h : i.ker = j.ker := hi.trans ker.symm
  let m : X ⟶ Z := IsClosedImmersion.lift i j h.le
  letI : IsIso m := IsClosedImmersion.isIso_lift i j h
  let e : X ≅ Z := asIso m
  have overImage : e.hom ≫ i = j := IsClosedImmersion.lift_fac i j h.le
  have nx : Nonempty X := not_isEmpty_iff.mp (fun hh => by
    have b := (topologicalKrullDim_eq_bot_iff_isEmpty X).2 hh
    rw [dim] at b
    exact WithBot.coe_ne_bot b)
  obtain ⟨dz,hz⟩ := flag.degree (Spinor.ambient_smooth_dimension k) (Spinor.ambient_integral k)
    (nx.map e.hom.base) (Spinor.ambient_dimension k).le
  exact (intersectionNumber_of_iso_over (projToSpecCoeff k 15) i e j overImage d dz dim.le
    (fun _ : Fin d => twistingSheaf (polyGrading k 15) 1)).trans hz

theorem ambient_degree_twelve :
    power (Spinor.embedding k) 10 (Spinor.ambient_dimension k).le = 12 := by
  obtain ⟨sm,dim⟩ := Pentagon.smooth_test_slice k
  have kernel : (Pentagon.inclusion k).ker = cut (Pentagon.rows k) :=
    (Scheme.IdealSheafData.ker_subschemeι _).trans (Pentagon.testIdeal_eq k)
  exact (degree_on_section (Pentagon.inclusion k) (Pentagon.rows k) kernel rfl sm dim).symm.trans
    (Pentagon.test_intersection_twelve k dim.le _)

theorem supplied_hyperplane_degree (L : Fin 7 → Lin k) (ker : j.ker = sectionIdeal (k := k) L)
    (sm : Smooth (j ≫ projToSpecCoeff k 15)) (dim : topologicalKrullDim X = 3) :
    letI : IsProper (j ≫ projToSpecCoeff k 15) := inferInstance
    selfIntersectionNumber k (j ≫ projToSpecCoeff k 15) (𝟙 X) 3 dim.le (cutTwist j 1) = 12 :=
  (intersectionNumber_restricted_source (projToSpecCoeff k 15) j 3 dim.le
    (fun _ => twistingSheaf (polyGrading k 15) 1)).symm.trans
    ((degree_on_section j L ker rfl sm dim).trans ambient_degree_twelve)

end
end FanoThreefolds.PanelE.GenusSeven.Flag
