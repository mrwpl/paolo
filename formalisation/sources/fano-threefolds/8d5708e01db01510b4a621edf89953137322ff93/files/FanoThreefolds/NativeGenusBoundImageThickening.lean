import StacksFrontier.AlgebraicGeometry.Thickenings.PicardTorsionGeneral
import StacksFrontier.AlgebraicGeometry.PuncturedSpectrumPicard.PicardRestrictionPullback

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.Thickenings Stacks.Picard
open Stacks.Cohomology.Generators (unitsSheaf)
open Stacks.Cohomology.LerayLowDegree (abelianCohomology abelianEdgeMap)
open Stacks.Picard.FirstCohomology (h1UnitsAddEquivPicard h1UnitsAddEquivPicard_naturality)
open Stacks.PuncturedSpectrumPicard (cohomologyRightDerivedExtIso unitsPushforwardMap_eq_unitsRestriction)

universe u

namespace FanoThreefolds.PanelE.GenusBound.ImageRoots

/-! The unit-kernel calculation of the hyperplane restriction argument,
kept here with its exact power equation on the next scheme. -/

private def LiftsRoots {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A → B) (m : ℤ) :=
  ∀ a b, m • b = f a → ∃ t, f t = b ∧ m • t = a

private theorem roots_of_exact {A B C D : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup D] (f : A →+ B) (g : B →+ C) (h : C →+ D)
    (ef : Function.Exact f g) (eg : Function.Exact g h) (m : ℤ)
    (left : Function.Surjective fun a : A => m • a)
    (right : Function.Injective fun d : D => m • d) : LiftsRoots g m := by
  intro b c hc
  have hzero : h c = 0 := by
    apply right
    change m • h c = m • (0 : D)
    rw [← map_zsmul, hc, (eg (g b)).2 ⟨b, rfl⟩, smul_zero]
  obtain ⟨z, hz⟩ := (eg c).1 hzero
  obtain ⟨a, ha⟩ := (ef (b - m • z)).1 (by rw [map_sub, map_zsmul, hz, hc, sub_self])
  obtain ⟨w, hw⟩ := left a
  have hmw : m • w = a := hw
  refine ⟨z + f w, ?_, ?_⟩
  · rw [map_add, hz, (ef (f w)).2 ⟨w,rfl⟩, add_zero]
  · rw [smul_add, ← map_zsmul, hmw, ha]
    abel

private theorem roots_conjugate {A B A' B' : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup A'] [AddCommGroup B'] (f : A → B) (g : A' → B')
    (e : A ≃+ A') (v : B ≃+ B') (comm : ∀ a, g (e a) = v (f a))
    (m : ℤ) (hf : LiftsRoots f m) : LiftsRoots g m := by
  intro a' b' equation
  have ha := comm (e.symm a')
  rw [e.apply_symm_apply] at ha
  have eqn : m • v.symm b' = f (e.symm a') := by
    apply v.injective
    rw [map_zsmul, v.apply_symm_apply, equation, ha]
  obtain ⟨z, hz, hpow⟩ := hf _ _ eqn
  refine ⟨e z, ?_, ?_⟩
  · rw [comm, hz, v.apply_symm_apply]
  · rw [← map_zsmul, hpow, e.apply_symm_apply]

attribute [local implicit_reducible] TopCat.Sheaf
attribute [local instance] Stacks.Thickenings.hasExtAbelianSheaf

private theorem kernel_cohomology_power {Y : TopCat.{u}}
    (F : TopCat.Sheaf AddCommGrpCat.{u} Y) (m : ℤ) (j : ℕ) (inv : IsIso (m • 𝟙 F)) :
    Function.Bijective fun z : CategoryTheory.Sheaf.H.{u} F j => m • z := by
  let e := cohomologyEquivOfIso (@asIso _ _ _ _ (m • 𝟙 F) inv) j
  have eq : (fun z : CategoryTheory.Sheaf.H.{u} F j => m • z) = e := by
    funext z
    exact (cohomology_map_zsmul_id_apply F j m z).symm
  rw [eq]
  exact e.bijective

private theorem lift_units {X Y : Scheme.{u}} (i : X ⟶ Y)
    (hi : IsThickening i) (m : ℤ) (hm : IsUnit (m : Γ(X, ⊤))) :
    LiftsRoots (unitsToSubCohomology i 1) m := by
  have hS := unitsKernelShortComplex_shortExact i hi
  have hiso := isIso_zsmul_kernel_unitsRestrictionSheafHom i hi m hm
  exact roots_of_exact
    (CategoryTheory.Sheaf.H.map.{u} (kernel.ι (unitsRestrictionSheafHom i)) 1)
    (unitsToSubCohomology i 1) (cohomologyBoundary hS 1)
    (cohomology_exact_middle hS 1) (cohomology_exact_quotient hS 1) m
    (kernel_cohomology_power _ m 1 hiso).2 (kernel_cohomology_power _ m 2 hiso).1

private theorem lift_derived {X Y : Scheme.{u}} (i : X ⟶ Y)
    (hi : IsThickening i) (m : ℤ) (hm : IsUnit (m : Γ(X, ⊤))) :
    LiftsRoots ((abelianCohomology.{u,u} Y ⊤ 1).map (unitsRestrictionSheafHom i)) m := by
  refine roots_conjugate (unitsToSubCohomology i 1) _
    ((cohomologyRightDerivedExtIso Y).app
      (unitsSheaf Y.toLocallyRingedSpace.toRingedSpace)).symm.addCommGroupIsoToAddEquiv
    ((cohomologyRightDerivedExtIso Y).app
      (pushforwardUnitsSheaf i)).symm.addCommGroupIsoToAddEquiv ?_ m (lift_units i hi m hm)
  intro x
  exact (ConcreteCategory.congr_hom
    ((cohomologyRightDerivedExtIso Y).inv.naturality (unitsRestrictionSheafHom i)) x).symm

/-- Any specified root of the restriction of an ambient line bundle lifts across a
thickening, with the specified power on the thickening itself. -/
theorem lift_across_thickening {X Y : Scheme.{u}} (i : X ⟶ Y)
    (hi : IsThickening i) (m : ℤ) (hm : IsUnit (m : Γ(X, ⊤)))
    (a : ofScheme Y) (b : ofScheme X) (eqn : m • b = schemePullbackClass i a) :
    ∃ t : ofScheme Y, schemePullbackClass i t = b ∧ m • t = a := by
  have edge := bijective_abelianEdgeMap_of_isClosedEmbedding i.base hi.1.isClosedEmbedding
    (unitsSheaf X.toLocallyRingedSpace.toRingedSpace)
  let e := AddEquiv.ofBijective ((abelianEdgeMap.{u,u} i.base 1).app
    (unitsSheaf X.toLocallyRingedSpace.toRingedSpace)).hom edge
  have lift : LiftsRoots (schemePullbackClass i) m := by
    refine roots_conjugate ((abelianCohomology.{u,u} Y ⊤ 1).map
      (unitsRestrictionSheafHom i)) _ (h1UnitsAddEquivPicard Y)
      (e.trans (h1UnitsAddEquivPicard X)) ?_ m (lift_derived i hi m hm)
    intro c
    rw [← unitsPushforwardMap_eq_unitsRestriction]
    exact (h1UnitsAddEquivPicard_naturality i c).symm
  exact lift a b eqn

end FanoThreefolds.PanelE.GenusBound.ImageRoots
