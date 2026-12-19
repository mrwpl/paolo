import FanoThreefolds.NativeGenusBoundPolarSheaf
import FanoThreefolds.NativeGenusBoundResidualSystem
import FanoThreefolds.PanelEPointResiduals

open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf)
open Stacks.ProjectiveFromSections (GeneratesStalks)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)

universe u
namespace FanoThreefolds.PanelE.GenusBound
open Projection GenericLine LowGenus

attribute [local instance] recognitionDivisorInvertible MvPolynomial.gradedAlgebra
attribute [local instance] PanelG.RegularCut.cutBaseInvertible PanelG.RegularCut.cutTwistInvertible
@[instance_reducible] noncomputable local instance tangentTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {Y Z : Scheme.{u}} {m n : ℕ}

set_option maxHeartbeats 500000 in
/-- After principalization an exact hyperplane base ideal supplies
global generation of the specified residual polarization. -/
theorem hyperplane_residual [IsIntegral Z]
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k m))
    (H : Y.Modules) (pol : PanelG.RegularCut.cutTwist j 1 ≅ H)
    (f : Z ⟶ Y) (B : Z.IdealSheafData) [IsEffectiveCartierDivisor B]
    {J : Type} (P : J → polyGrading k m 1) (eq : (hyperplaneSystem j P).comap f = B) :
    ∃ M : Z.Modules, Stacks.Ample.IsInvertibleModule Z M ∧
      Nonempty (M ⊗ divisorSheaf B ≅ (Scheme.Modules.pullback f).obj H) ∧
      GeneratesStalks (id : Γ(M, ⊤) → Γ(M, ⊤)) := by
  let L : (AlgebraicGeometry.Proj (polyGrading k m)).Modules := twistingSheaf (polyGrading k m) 1
  let T : Y.Modules := PanelG.RegularCut.cutTwist j 1
  let G := (Scheme.Modules.pullback f).obj T
  letI : Stacks.Ample.IsInvertibleModule (AlgebraicGeometry.Proj (polyGrading k m)) L :=
    PanelG.RegularCut.cutBaseInvertible k m 1
  letI : Stacks.Ample.IsInvertibleModule Y T := PanelG.RegularCut.cutTwistInvertible j 1
  letI : Stacks.Ample.IsInvertibleModule Z G := isInvertible_pullbackObj f T
  let t (i : J) : Γ(L, ⊤) := degreeSection (polyGrading k m) 1 (P i)
  let r (i : J) : Γ(G, ⊤) := pullbackGlobalSections f T (pullbackGlobalSections j L (t i))
  have base : (⨆ i, zeroScheme Z G (r i)) = B := by
    refine Eq.trans ?_ eq
    unfold hyperplaneSystem
    rw [(Scheme.IdealSheafData.map_gc f).l_iSup]
    apply iSup_congr
    intro i
    exact (Stacks.Divisors.zeroScheme_pullback f T (pullbackGlobalSections j L (t i))).trans
      (congrArg (fun I : Y.IdealSheafData => I.comap f)
        (Stacks.Divisors.zeroScheme_pullback j L (t i)))
  obtain ⟨M,invM,e,gen,_⟩ := residual_system G B r base
  exact ⟨M,invM,⟨e ≪≫ (Scheme.Modules.pullback f).mapIso pol⟩,gen⟩

theorem point_ker_nonzero (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p]
    (dim : topologicalKrullDim Y = 3) : p.ker ≠ ⊥ := by
  intro h
  letI : IsIso p := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr h
  have zero : topologicalKrullDim (Spec (.of k)) = 0 := topologicalKrullDim_eq_zero_of_subsingleton
  have eq : topologicalKrullDim (Spec (.of k)) = topologicalKrullDim Y :=
    IsHomeomorph.topologicalKrullDim_eq _ p.homeomorph.isHomeomorph
  exact (by decide : (3 : WithBot ℕ∞) ≠ 0) ((eq.trans dim).symm.trans zero)

set_option maxHeartbeats 700000 in
/-- There is an original-field point where the complete system
of the pullback anticanonical class minus twice the exceptional
divisor is generated everywhere on the point blowup. -/
theorem tangent_generation [IsAlgClosed k] [CharZero k]
    (s : Y ⟶ Spec (.of k)) [variety : IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim Y = 3) (v : AtVolume s dim (2 * (n : ℤ) + 8))
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k (n+6))) [IsClosedImmersion j]
    (comp : CompletePolarization s j) :
    ∃ p : Spec (.of k) ⟶ Y, p ≫ s = 𝟙 _ ∧ IsClosedImmersion p ∧ p.ker ≠ ⊥ ∧
      ∃ M : (blowUp p.ker).Modules, Stacks.Ample.IsInvertibleModule _ M ∧
        Nonempty (M ⊗ divisorSheaf ((exceptionalIdeal p.ker)^2) ≅
          (Scheme.Modules.pullback (blowUpToBase p.ker)).obj (sheafDual (canonicalBundle s))) ∧
        GeneratesStalks (id : Γ(M, ⊤) → Γ(M, ⊤)) := by
  let a : Fin (n+7) := 0
  obtain ⟨F,p,inside,x,_,each,overk,coord,xa,_,avoid⟩ :=
    tangent_centre.{u,u} s dim v j comp a
  letI closed : IsClosedImmersion p := isClosedImmersion_of_comp_eq_id s p overk
  have nz := point_ker_nonzero p dim
  letI : IsIntegral Y := variety.toIsVariety.toIsIntegral
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  letI : IsIntegral (blowUp p.ker) := isIntegral_blowUp p.ker nz
  let f := blowUpToBase p.ker
  let E := exceptionalIdeal p.ker
  letI cart : IsEffectiveCartierDivisor (p.ker.comap f) :=
    Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal p.ker
  letI : IsEffectiveCartierDivisor (E^2) := Stacks.Divisors.isEffectiveCartierDivisor_pow cart 2
  have overSpec : p ≫ j ≫ projToSpecCoeff k (n+6) = 𝟙 _ :=
    (congrArg (fun g => p ≫ g) comp.1).trans overk
  have rep := point_presents a x j p overSpec inside coord
  have eq := polar_base_ideal j p a x xa rep F each avoid f
  exact ⟨p,overk,closed,nz,hyperplane_residual j (sheafDual (canonicalBundle s))
    comp.2.1.some f (E^2) (fun i => polarForm x (F i)) eq⟩

end FanoThreefolds.PanelE.GenusBound
