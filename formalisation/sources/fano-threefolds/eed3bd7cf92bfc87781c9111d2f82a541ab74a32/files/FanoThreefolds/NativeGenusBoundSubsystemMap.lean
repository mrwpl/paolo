import FanoThreefolds.PanelEProjectedSystems
import FanoThreefolds.PanelEResidualSmallAmpleHyperplaneCharts
import FanoThreefolds.PanelGRegularCutTarget
import StacksFrontier.AlgebraicGeometry.Chow.FlatPullbackCycles.SchemeTheoreticImage
import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemeBaseChange.PullbackSections
import StacksFrontier.AlgebraicGeometry.Variety.Curve.NonpositiveDegreeSection

/-! The scheme image of a subsystem, with its polarization and the
identities of individual sections on the full domain of definition. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff X_mem_one)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections (globalSectionsModule)
open Stacks.NonvanishingOpen (nonvanishingOpen)
open Stacks.ProjectiveChart (subschemeChart)
open MMP.Threefold.Bridges (systemSection)
open FanoThreefolds.PanelG.RegularCut (cutTwist)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Ratio

attribute [local instance] MvPolynomial.gradedAlgebra globalSectionsModule recognitionDivisorInvertible
attribute [local instance] PanelG.RegularCut.cutTwistInvertible PanelG.RegularCut.cutBaseInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
variable {k : Type u} [Field k] {X Y Z : Scheme.{u}} {m : ℕ}

def systemDomain (H : Y.Modules) [Stacks.Ample.IsInvertibleModule Y H]
    (v : Fin (m+1) → Γ(H,⊤)) : Y.Opens :=
  ⨆ i, nonvanishingOpen Y H (v i)

theorem generic_nonvanishing [IsIntegral Y] (H : Y.Modules) [Stacks.Ample.IsInvertibleModule Y H]
    (t : Γ(H,⊤)) (ne : t ≠ 0) : genericPoint Y ∈ nonvanishingOpen Y H t := by
  have h := nonempty_nonvanishingLocus_of_ne_zero (X := Y) H t ne
  rw [nonvanishingLocus_sectionsOfTop_eq] at h
  obtain ⟨x,hx⟩ := h
  exact (genericPoint_specializes x).mem_open (nonvanishingOpen Y H t).isOpen hx

private theorem subsystem_map (s : Y ⟶ Spec (.of k))
    (H : Y.Modules) [Stacks.Ample.IsInvertibleModule Y H] (v : Fin (m+1) → Γ(H,⊤)) :
    let U := systemDomain H v
    let M := (Scheme.Modules.pullback U.ι).obj H
    ∃ j : U.toScheme ⟶ AlgebraicGeometry.Proj (polyGrading k m),
      j ≫ projToSpecCoeff k m = U.ι ≫ s ∧
      ∃ e : cutTwist j 1 ≅ M,
        ∀ i, e.hom.app ⊤ (smallAmplePivotSection j i) = pullbackGlobalSections U.ι H (v i) := by
  classical
  intro U M
  letI : U.toScheme.Over (Spec (.of k)) := ⟨U.ι ≫ s⟩
  letI : Stacks.Ample.IsInvertibleModule U.toScheme M := isInvertible_pullbackObj _ _
  let b : Fin (m+1) → Γ(M,⊤) := fun i => pullbackGlobalSections U.ι H (v i)
  have cover : (⨆ i, nonvanishingOpen U.toScheme M (b i)) = ⊤ :=
    Stacks.AlgebraicGeometry.GeneratingSectionsRestrict.iSup_nonvanishingOpen_pullbackGlobalSections_eq_top
      H v (show U ≤ systemDomain H v from le_rfl)
  have free : (⨆ t : Fin (m+1) → k, nonvanishingOpen U.toScheme M (systemSection b t)) = ⊤ := by
    apply top_unique
    refine cover.ge.trans (iSup_le fun i => ?_)
    have ev : systemSection (k := k) (L := M) b (Pi.single i 1) = b i :=
      (Fintype.linearCombination_apply_single k b i (1 : k)).trans (one_smul k (b i))
    exact (congrArg (nonvanishingOpen U.toScheme M) ev.symm).le.trans
      (le_iSup (fun t : Fin (m+1) → k => nonvanishingOpen U.toScheme M (systemSection b t))
        (Pi.single i 1))
  let basis := Pi.basisFun k (Fin (m+1))
  let j := projectedGeneratedMap basis M (systemSection b) free
  refine ⟨j,?_,projectedGeneratedTuple_coordinates M b free⟩
  rw [Stacks.ProjectiveCohomology.projToSpecCoeff_eq_projModelToSpec]
  exact projectedGeneratedMap_over basis M (systemSection b) free

private theorem factor_tuple {P : Scheme.{u}} {ι : Type}
    (g : X ⟶ Z) (z : Z ⟶ P) (j : X ⟶ P) (fac : g ≫ z = j)
    (L : P.Modules) (t : ι → Γ(L,⊤)) (M : X.Modules) (v : ι → Γ(M,⊤))
    (h : ∃ e : (Scheme.Modules.pullback j).obj L ≅ M,
      ∀ i, e.hom.app ⊤ (pullbackGlobalSections j L (t i)) = v i) :
    ∃ a : (Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback z).obj L) ≅ M,
      ∀ i, a.hom.app ⊤ (pullbackGlobalSections g ((Scheme.Modules.pullback z).obj L)
        (pullbackGlobalSections z L (t i))) = v i := by
  rw [← fac] at h
  obtain ⟨e,he⟩ := h
  let c := (Scheme.Modules.pullbackComp g z).app L
  refine ⟨c ≪≫ e,fun i => ?_⟩
  have eq : c.hom.app ⊤ (pullbackGlobalSections g ((Scheme.Modules.pullback z).obj L)
      (pullbackGlobalSections z L (t i))) = pullbackGlobalSections (g ≫ z) L (t i) :=
    ConcreteCategory.congr_hom (pullbackGlobalSections_comp_hom g z L) (t i)
  exact (congrArg (fun x : Γ((Scheme.Modules.pullback (g ≫ z)).obj L,⊤) =>
    e.hom.app ⊤ x) eq).trans (he i)

/-- The same sections on a factorization through a closed image. -/
private theorem factor_coordinates (g : X ⟶ Z)
    (z : Z ⟶ AlgebraicGeometry.Proj (polyGrading k m))
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k m)) (fac : g ≫ z = j)
    (M : X.Modules) (v : Fin (m+1) → Γ(M,⊤)) (e : cutTwist j 1 ≅ M)
    (he : ∀ i, e.hom.app ⊤ (smallAmplePivotSection j i) = v i) :
    ∃ a : (Scheme.Modules.pullback g).obj (cutTwist z 1) ≅ M,
      ∀ i, a.hom.app ⊤ (pullbackGlobalSections g (cutTwist z 1) (smallAmplePivotSection z i)) =
        v i := by
  let P := AlgebraicGeometry.Proj (polyGrading k m)
  let L : P.Modules := twistingSheaf (polyGrading k m) 1
  let t : Fin (m+1) → Γ(L,⊤) := fun i =>
    degreeSection (polyGrading k m) 1 ⟨MvPolynomial.X i,X_mem_one k m i⟩
  exact factor_tuple g z j fac L t M v ⟨e,he⟩

/-- A tuple containing a nonzero section defines a dominant map to
an integral closed image. Its given sections pull back individually. -/
theorem system_image [IsIntegral Y] [NoetherianSpace Y] (s : Y ⟶ Spec (.of k))
    (H : Y.Modules) [Stacks.Ample.IsInvertibleModule Y H]
    (v : Fin (m+1) → Γ(H,⊤)) (ne : v 0 ≠ 0) :
    let U := systemDomain H v
    let M := (Scheme.Modules.pullback U.ι).obj H
    ∃ (Z : Scheme.{u}) (z : Z ⟶ AlgebraicGeometry.Proj (polyGrading k m)) (g : U.toScheme ⟶ Z),
      IsIntegral Z ∧ IsClosedImmersion z ∧ IsDominant g ∧
      g ≫ z ≫ projToSpecCoeff k m = U.ι ≫ s ∧
      ∃ a : (Scheme.Modules.pullback g).obj (cutTwist z 1) ≅ M,
        ∀ i, a.hom.app ⊤ (pullbackGlobalSections g (cutTwist z 1) (smallAmplePivotSection z i)) =
          pullbackGlobalSections U.ι H (v i) := by
  intro U M
  have mem : genericPoint Y ∈ U := by
    change genericPoint Y ∈ ⨆ i, nonvanishingOpen Y H (v i)
    exact Opens.mem_iSup.mpr ⟨0,generic_nonvanishing H (v 0) ne⟩
  letI : Nonempty U.toScheme := ⟨⟨_,mem⟩⟩
  letI : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  letI : NoetherianSpace U.toScheme := NoetherianSpace.set (U : Set Y)
  obtain ⟨j,overK,e,he⟩ := subsystem_map s H v
  letI : QuasiCompact j := quasiCompact_of_noetherianSpace_source j
  refine ⟨j.image,j.imageι,j.toImage,Stacks.Chow.isIntegral_image j,
    inferInstanceAs (IsClosedImmersion j.ker.subschemeι),inferInstanceAs (IsDominant j.toImage),
    ?_,factor_coordinates j.toImage j.imageι j j.toImage_imageι M
      (fun i => pullbackGlobalSections U.ι H (v i)) e he⟩
  rw [← Category.assoc,j.toImage_imageι]
  exact overK

end
end FanoThreefolds.PanelE.GenusBound.Ratio
