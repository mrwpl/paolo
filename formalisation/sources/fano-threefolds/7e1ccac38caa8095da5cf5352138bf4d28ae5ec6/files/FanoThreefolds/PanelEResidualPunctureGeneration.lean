import FanoThreefolds.PanelEResidualRegularFirstMember
import StacksFrontier.AlgebraicGeometry.FinGenFromCover.Powers
import FanoThreefolds.PanelEResidualPuncturePencil

section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.Ample (tensorPowModule)

universe u
namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

/-- Depth needed by Hartogs at the omitted points follows from S₂ on the
given surface. Singularity and nonnormality on the retained open are allowed. -/
theorem residualPuncture_depth {S : Scheme.{u}} [IsLocallyNoetherian S]
    (s2 : HasPropertySk S 2) (U : S.Opens)
    (big : ∀ x : S, x ∉ U → (2 : ℕ∞) ≤ codimension (IrreducibleCloseds.closureSingleton x)) :
    ∀ x : S, x ∉ (U : Set S) → (2 : ℕ∞) ≤ Module.depth (S.presheaf.stalk x)
      (IsLocalRing.maximalIdeal (S.presheaf.stalk x)) (S.presheaf.stalk x) := by
  intro x hx
  have d : ((2 : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim (S.presheaf.stalk x) := by
    rw [ringKrullDim_stalk_eq_coheight, coheight_eq_codimension_closureSingleton]
    exact WithBot.coe_le_coe.mpr (big x hx)
  have e := (hasPropertySk_iff S 2).1 s2 x
  have cast : ((2 : ℕ) : WithBot ℕ∞) = ((2 : ℕ∞) : WithBot ℕ∞) := by norm_num
  rw [cast] at e
  exact WithBot.coe_le_coe.mp ((le_min le_rfl d).trans e)

/-- Restricting an invertible sheaf across the missing codimension-two
points preserves its actual global sections on a possibly nonnormal surface. -/
theorem residualPuncture_sections {k : Type u} [Field k] {S : Scheme.{u}} [IsLocallyNoetherian S]
    (p : S ⟶ Spec (.of k)) [IsVariety k p] [IsProper p] (s2 : HasPropertySk S 2) (U : S.Opens)
    (big : ∀ x : S, x ∉ U → (2 : ℕ∞) ≤ codimension (IrreducibleCloseds.closureSingleton x))
    (N : S.Modules) [Stacks.Ample.IsInvertibleModule S N] :
    Function.Bijective (pullbackGlobalSections U.ι N) := by
  letI : IsIntegral S := (inferInstance : IsVariety k p).toIsIntegral
  letI : N.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k p N
  letI := Stacks.FundamentalGroup.DepthCoherence.isIso_unit_of_isReflexive U N
    (isReflexive_of_isInvertible S N) (residualPuncture_depth s2 U big)
  unfold pullbackGlobalSections
  apply ConcreteCategory.bijective_of_isIso

/-- The pencil hyperplane root extends as an invertible sheaf across its
regular punctures; the stated power is an isomorphism over the whole surface. -/
theorem residualPuncture_extends_pencil_power {k : Type u} [Field k] {S : Scheme.{u}}
    [IsLocallyNoetherian S] (p : S ⟶ Spec (.of k)) [IsVariety k p] [IsProper p]
    (s2 : HasPropertySk S 2) (U : S.Opens)
    (regular : ∀ x : S, x ∉ U → IsRegularLocalRing (S.presheaf.stalk x))
    (big : ∀ x : S, x ∉ U → (2 : ℕ∞) ≤ codimension (IrreducibleCloseds.closureSingleton x))
    (h : U.toScheme ⟶ AlgebraicGeometry.Proj (polyGrading k 1)) (m : ℤ)
    (M : S.Modules) [Stacks.Ample.IsInvertibleModule S M]
    (pol : (Scheme.Modules.pullback h).obj (twistingSheaf (polyGrading k 1) m) ≅
      (Scheme.Modules.pullback U.ι).obj M) :
    ∃ (N : S.Modules) (inv : Stacks.Ample.IsInvertibleModule S N),
      letI := inv
      Nonempty ((Scheme.Modules.pullback h).obj (twistingSheaf (polyGrading k 1) 1) ≅
        (Scheme.Modules.pullback U.ι).obj N) ∧
      Nonempty (tensorPowModule S N m ≅ M) ∧ Function.Bijective (pullbackGlobalSections U.ι N) := by
  letI : IsIntegral S := (inferInstance : IsVariety k p).toIsIntegral
  let T : (AlgebraicGeometry.Proj (polyGrading k 1)).Modules := twistingSheaf (polyGrading k 1) (1 : ℤ)
  letI : Stacks.Ample.IsInvertibleModule _ T :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf _
      (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 1) 1
  let F := (Scheme.Modules.pullback h).obj T
  letI := isInvertible_pullbackObj h T
  obtain ⟨N,invN,⟨e⟩⟩ := exists_isInvertible_pullback_iso_of_isLocallyNoetherian U F (fun x hx => by
    letI := regular x hx
    exact IsRegularLocalRing.uniqueFactorizationMonoid _)
  letI : Stacks.Ample.IsInvertibleModule S N := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ N).1 invN
  let Nu := (Scheme.Modules.pullback U.ι).obj N
  letI := isInvertible_pullbackObj U.ι N
  let P := tensorPowModule S N m
  letI : Stacks.Ample.IsInvertibleModule S P := Stacks.Ample.isInvertibleModule_tensorPowModule S N m
  let changeOfPower : (Scheme.Modules.pullback U.ι).obj P ≅ (Scheme.Modules.pullback U.ι).obj M :=
    Stacks.AlgebraicGeometry.HyperplaneTwistSequence.pullbackTensorPowModuleIntIso U.ι N m ≪≫
      (PanelB.polynomialPullbackTwistPower h Nu e m).symm ≪≫ pol
  refine ⟨N,inferInstance,⟨e⟩,?_,residualPuncture_sections p s2 U big N⟩
  exact nonempty_iso_of_nonempty_restrict_iso U (residualPuncture_depth s2 U big)
    P M (SheafOfModules.isCoherent_of_isInvertible k p P) (isReflexive_of_isInvertible S P)
    (SheafOfModules.isCoherent_of_isInvertible k p M) (isReflexive_of_isInvertible S M)
    ⟨(Scheme.Modules.restrictFunctorIsoPullback U.ι).app P ≪≫ changeOfPower ≪≫
      ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app M).symm⟩

end FanoThreefolds.PanelE

end

section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open Stacks.NonvanishingOpen (nonvanishingOpen)
open Stacks.Ample (tensorPowModule)

universe u
namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

local elab "puncturePositiveTwoCuts%" : term =>
  Lean.Meta.mkConstWithFreshMVarLevels (Lean.mkPrivateNameCore
    `FanoThreefolds.PanelEResidualRegularFirstMember `FanoThreefolds.PanelE.residualTwoCuts_square_pos)

/-- Two sections of a line of nonpositive square with no common curve cannot
have a common point on a proper integral Cohen–Macaulay surface. -/
theorem residualPuncture_nonpositiveSquare_covers {k : Type u} [Field k] {S : Scheme.{u}}
    (p : S ⟶ Spec (.of k)) [IsProper p] [IsIntegral S] (ds : topologicalKrullDim S = 2)
    (cm : IsCohenMacaulay S) (N : S.Modules) [Stacks.Ample.IsInvertibleModule S N]
    (a b : Γ(N,⊤)) (na : a ≠ 0) (sq : selfIntersectionNumber k p (𝟙 S) 2 ds.le N ≤ 0)
    (codim : ∀ x : S, codimension (IrreducibleCloseds.closureSingleton x) = 1 →
      x ∈ nonvanishingOpen S N a ∨ x ∈ nonvanishingOpen S N b) :
    ∀ x : S, x ∈ nonvanishingOpen S N a ∨ x ∈ nonvanishingOpen S N b := by
  classical
  letI : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian p
  let C := zeroScheme S N a
  let i := C.subschemeι
  let z := Stacks.SheafOfModules.sectionsOfTop N a
  have za : z.eval (op ⊤) = a := Stacks.SheafOfModules.sectionsOfTop_eval_top N _
  have rz := isRegularSection_of_eval_top_ne_zero N z (za.trans_ne na)
  letI cart : Stacks.Divisors.IsEffectiveCartierDivisor C :=
    isEffectiveCartierDivisor_zeroScheme_of_ne_zero N a na
  letI : IsLocallyNoetherian C.subscheme := LocallyOfFiniteType.isLocallyNoetherian i
  letI : CompactSpace C.subscheme := QuasiCompact.compactSpace_of_compactSpace (i ≫ p)
  letI : IsNoetherian C.subscheme := {}
  let G := (Scheme.Modules.pullback i).obj N
  letI := isInvertible_pullbackObj i N
  let w := Stacks.SheafOfModules.sectionsOfTop G (pullbackGlobalSections i N b)
  have rw' : IsRegularSection _ _ w := by
    apply (Stacks.Divisors.isRegularSection_iff_forall_associatedPoint_notMem_maximalSmul G _).2
    intro y hy
    have s1 := (isCohenMacaulay_iff_forall_hasPropertySk C.subscheme).1 (cartierCutCohenMacaulay C cart cm) 1
    letI : (SheafOfModules.unit C.subscheme.ringCatSheaf).IsCoherent := by infer_instance
    have purity := schemeAssociatedPoints_eq_genericPoints_of_hasNoEmbeddedPoints C.subscheme
      ((hasNoEmbeddedAssociatedPoints_iff_hasPropertySk_one C.subscheme (SheafOfModules.unit C.subscheme.ringCatSheaf)).2
        ((structureSheaf_sheafHasPropertySk_one_iff C.subscheme).2 s1))
    rw [purity] at hy
    rw [Stacks.SheafOfModules.sectionsOfTop_eval_top,
      ← Stacks.NonvanishingSpelling.mem_nonvanishingOpen_iff C.subscheme G _ y,
      Stacks.AlgebraicGeometry.GeneratingSectionsRestrict.nonvanishingOpen_pullbackGlobalSections]
    exact (codim (i y) (fixedCartier_component_generic_codimension C cart y hy)).resolve_left
      (fun live => (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme N a (i y)).1 live y.2)
  let Z := zeroScheme C.subscheme G (w.eval (op ⊤))
  letI : Stacks.Divisors.IsEffectiveCartierDivisor Z :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection C.subscheme G w).2 rw'
  have pull : Z = (zeroScheme S N b).comap i := by
    dsimp only [Z,w]
    rw [Stacks.SheafOfModules.sectionsOfTop_eval_top]
    exact Stacks.Divisors.zeroScheme_pullback i N b
  intro x
  by_contra! neither
  have ca : x ∈ C.supportSet := by
    by_contra outside
    exact neither.1 ((mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme N a x).2 outside)
  have cb : x ∈ (zeroScheme S N b).supportSet := by
    by_contra outside
    exact neither.2 ((mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme N b x).2 outside)
  let y : C.subscheme := ⟨x,ca⟩
  have hit : y ∈ Z.support := by rw [pull,Scheme.IdealSheafData.support_comap]; exact cb
  have lineC : N ≅ Stacks.Divisors.invertibleSheaf C := by
    change N ≅ Stacks.Divisors.invertibleSheaf' (zeroScheme S N a)
    exact invertibleSheafIsoZeroSchemeOfIsRegularSection N z rz ≪≫
      eqToIso (congrArg (fun v : Γ(N,⊤) => (Stacks.Divisors.invertibleSheaf' (zeroScheme S N v) : S.Modules)) za)
  exact (not_lt_of_ge sq) (puncturePositiveTwoCuts% p ds N C Z ⟨y,hit⟩ lineC
    (invertibleSheafIsoZeroSchemeOfIsRegularSection G w rw'))

section Powers

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso Stacks.SheafInternalHom.isLocalization_sheafify
  Stacks.SheafInternalHom.monoidalCategory Stacks.SheafInternalHom.sheafifyMonoidal
  Stacks.SheafInternalHom.braidedCategory Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory Stacks.SectionRingGeometric.schemePreadditive
  Stacks.SectionRingGeometric.schemeTensorRightAdditive

/-- Positive powers of the actual sections of a generated line generate
every stalk of its positive tensor powers. -/
theorem residualPuncture_power_generated {S : Scheme.{u}} (N M : S.Modules)
    [Stacks.Ample.IsInvertibleModule S N] [Stacks.Ample.IsInvertibleModule S M]
    (m : ℕ) (positive : 1 ≤ m) (e : tensorPowModule S N (m : ℤ) ≅ M)
    (free : ∀ x : S, ∃ a : Γ(N,⊤), x ∈ nonvanishingOpen S N a) :
    ∀ x : S, ∃ t : Γ(M,⊤), x ∈ nonvanishingOpen S M t := by
  intro x
  obtain ⟨a,ha⟩ := free x
  let one : N ≅ tensorPowModule S N ((1 : ℕ) : ℤ) :=
    (Stacks.Ample.tensorPowModuleOneIso S N).symm ≪≫
      eqToIso (congrArg (tensorPowModule S N) (by decide : (1 : ℤ) = ((1 : ℕ) : ℤ)))
  obtain ⟨u,hu⟩ := Stacks.AmpleFiniteAvoidance.exists_powSections_nvLocus_eq N 1 (one.hom.app ⊤ a)
  obtain ⟨v,hv⟩ := Stacks.AmpleAffineAvoidance.exists_pow_of_dvd N u (one_dvd m) positive
  obtain ⟨w,hw⟩ := Stacks.FinGenFromCover.exists_global_nonvanishingLocus_eq N m v
  refine ⟨e.hom.app ⊤ w,?_⟩
  change x ∈ Stacks.Ample.nonvanishingLocus M _
  rw [Stacks.Ample.nonvanishingLocus_congr e w,hw,hv,hu]
  change x ∈ Stacks.Ample.nonvanishingLocus N a at ha
  exact (Stacks.Ample.nonvanishingLocus_congr one a).ge ha

end Powers
end FanoThreefolds.PanelE

end

section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open Stacks.ProjectiveFromSections Stacks.ProjectiveSpaceModuli
open Stacks.AmpleProjectiveImmersion (projectiveSpaceTwistingSheaf)
open Stacks.AlgebraicGeometry.ProjBaseChange (polynomialComparison)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.NonvanishingOpen (nonvanishingOpen)

universe u
namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

/-- The native two projective coordinates pull back to two global sections
covering the entire domain of the indicated polynomial projective-line map. -/
theorem residualPuncture_coordinates {k : Type u} [Field k] {T : Scheme.{u}}
    (h : T ⟶ AlgebraicGeometry.Proj (polyGrading k 1)) (L : T.Modules)
    [Stacks.Ample.IsInvertibleModule T L]
    (e : (Scheme.Modules.pullback h).obj (twistingSheaf (polyGrading k 1) 1) ≅ L) :
    ∃ w : Fin 2 → Γ(L,⊤), ∀ x : T, ∃ j, x ∈ nonvanishingOpen T L (w j) := by
  let c := (polynomialComparison k 1).iso
  let B := Spec (.of k)
  let P := projectiveSpaceTwistingSheaf 1 B
  let O := twistingSheaf (polyGrading k 1) 1
  let cmp : (Scheme.Modules.pullback c.inv).obj P ≅ O :=
    (Scheme.Modules.pullbackCongr (Stacks.ProjectiveCohomology.polynomialComparison_iso_inv k 1)).app _ ≪≫
      Stacks.ProjectiveCohomology.pullbackProjModelIsoHomTwistOverIso k 1 1
  let iso : (Scheme.Modules.pullback (h ≫ c.inv)).obj P ≅ L :=
    ((Scheme.Modules.pullbackComp h c.inv).app P).symm ≪≫ (Scheme.Modules.pullback h).mapIso cmp ≪≫ e
  let τ := pullbackTuple (h ≫ c.inv) (universalTupleOver 1 B)
  refine ⟨fun j => iso.hom.app ⊤ (τ.coord j),?_⟩
  intro x
  obtain ⟨j,hj⟩ := exists_mem_nvCover_of_generatesStalks τ.coord τ.generates x
  exact ⟨j,(Stacks.Ample.nonvanishingLocus_congr iso (τ.coord j)).ge hj⟩

/-- On a possibly singular proper Cohen–Macaulay surface the line extending
the pencil root is generated on every stalk as soon as its square is
nonpositive. The given positive tensor power therefore generates everywhere. -/
theorem residualPuncture_pencilPower_generates {k : Type u} [Field k] {S : Scheme.{u}}
    [IsLocallyNoetherian S] (p : S ⟶ Spec (.of k)) [IsVariety k p] [IsProper p]
    (cm : IsCohenMacaulay S) (ds : topologicalKrullDim S = 2)
    (U : S.Opens) (live : (U : Set S).Nonempty)
    (big : ∀ x : S, x ∉ U → (2 : ℕ∞) ≤ codimension (IrreducibleCloseds.closureSingleton x))
    (h : U.toScheme ⟶ AlgebraicGeometry.Proj (polyGrading k 1))
    (N M : S.Modules) [Stacks.Ample.IsInvertibleModule S N] [Stacks.Ample.IsInvertibleModule S M]
    (e : (Scheme.Modules.pullback h).obj (twistingSheaf (polyGrading k 1) 1) ≅
      (Scheme.Modules.pullback U.ι).obj N)
    (m : ℕ) (positive : 1 ≤ m) (power : Stacks.Ample.tensorPowModule S N (m : ℤ) ≅ M)
    (square : selfIntersectionNumber k p (𝟙 S) 2 ds.le N ≤ 0) :
    ∀ x : S, ∃ a : Γ(M,⊤), x ∈ nonvanishingOpen S M a := by
  classical
  letI : IsIntegral S := (inferInstance : IsVariety k p).toIsIntegral
  let L := (Scheme.Modules.pullback U.ι).obj N
  letI := isInvertible_pullbackObj U.ι N
  obtain ⟨w,cover⟩ := residualPuncture_coordinates h L e
  have sur := (residualPuncture_sections p ((isCohenMacaulay_iff_forall_hasPropertySk S).1 cm 2) U big N).surjective
  choose v hv using fun j => sur (w j)
  have hit (x : S) (hx : x ∈ U) : x ∈ nonvanishingOpen S N (v 0) ∨ x ∈ nonvanishingOpen S N (v 1) := by
    let y : U.toScheme := ⟨x,hx⟩
    obtain ⟨j,liveJ⟩ := cover y
    have pull := Stacks.AlgebraicGeometry.GeneratingSectionsRestrict.nonvanishingOpen_pullbackGlobalSections
      U.ι N (v j)
    have mem : y ∈ nonvanishingOpen U.toScheme L (pullbackGlobalSections U.ι N (v j)) :=
      (congrArg (fun a : Γ(L,⊤) => y ∈ nonvanishingOpen U.toScheme L a) (hv j)).mpr liveJ
    have orig : x ∈ nonvanishingOpen S N (v j) := (congrArg (fun V : U.toScheme.Opens => y ∈ V) pull).mp mem
    fin_cases j <;> first | exact Or.inl orig | exact Or.inr orig
  have codim (x : S) (one : codimension (IrreducibleCloseds.closureSingleton x) = 1) :
      x ∈ nonvanishingOpen S N (v 0) ∨ x ∈ nonvanishingOpen S N (v 1) := by
    apply hit
    by_contra outside
    have bound := big x outside
    rw [one] at bound
    exact (by decide : ¬ (2 : ℕ∞) ≤ 1) bound
  apply residualPuncture_power_generated N M m positive power
  by_cases nz : v 0 ≠ 0
  · intro x
    exact (residualPuncture_nonpositiveSquare_covers p ds cm N (v 0) (v 1) nz square codim x).elim
      (fun a => ⟨v 0,a⟩) (fun b => ⟨v 1,b⟩)
  · have z : v 0 = 0 := not_not.mp nz
    have other : v 1 ≠ 0 := by
      intro z'
      obtain ⟨x,hx⟩ := live
      have no (j : Fin 2) (eq : v j = 0) : x ∉ nonvanishingOpen S N (v j) := by
        change x ∉ Stacks.Ample.nonvanishingLocus N (v j)
        rw [eq,Stacks.Ample.nonvanishingLocus_zero]
        exact Set.notMem_empty _
      exact (hit x hx).elim (no 0 z) (no 1 z')
    intro x
    exact (residualPuncture_nonpositiveSquare_covers p ds cm N (v 1) (v 0) other square
      (fun y hy => (codim y hy).symm) x).elim (fun b => ⟨v 1,b⟩) (fun a => ⟨v 0,a⟩)

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections (globalSectionsModule morphismOfGeneratingSections)
open Stacks.NonvanishingOpen (nonvanishingOpen)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open MMP.Threefold.Bridges (systemSection pullTwist pulledSystem)

universe u
namespace FanoThreefolds.PanelE

attribute [local instance] globalSectionsModule recognitionDivisorInvertible MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

/-- The resolved pencil gives its projective-line factor on the given open.
The open may contain singular points; the centres of resolution lie outside it. -/
theorem residualPuncture_partial_factors {k : Type u} [Field k] [IsAlgClosed k]
    {S Y : Scheme.{u}} [S.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [IsIntegral S] [IsProper (S ↘ Spec (.of k))] [IsProper (Y ↘ Spec (.of k))]
    (ds : topologicalKrullDim S = 2)
    (van : Subsingleton (cohomologyOverField k (S ↘ Spec (.of k)) (SheafOfModules.unit S.ringCatSheaf) 1))
    (dy : topologicalKrullDim Y = 1) (f : S.PartialMap Y)
    [f.IsOver (Spec (.of k))] [IsDominant f.hom] (finite : ((f.domain : Set S)ᶜ).Finite)
    (reg : ∀ x ∉ f.domain, IsRegularLocalRing (S.presheaf.stalk x)) :
    ∃ (h : f.domain.toScheme ⟶ AlgebraicGeometry.Proj (polyGrading k 1))
      (a : AlgebraicGeometry.Proj (polyGrading k 1) ⟶ Y),
      h ≫ a = f.hom ∧ h ≫ projToSpecCoeff k 1 = f.domain.ι ≫ S ↘ Spec (.of k) ∧
      a ≫ Y ↘ Spec (.of k) = projToSpecCoeff k 1 ∧ IsFinite a := by
  obtain ⟨Z,b,g,a,_,iso,_,_,_,_,overG,overA,_,_,_,finiteA,agree⟩ :=
    residualRationalCurveMap_regularPunctures_to_projectiveLine (k := k) ds van dy f finite reg
  let r := pullback.snd b f.domain.ι
  let l := pullback.fst b f.domain.ι
  letI : IsIso r := iso
  refine ⟨inv r ≫ l ≫ g,a,?_,?_,overA,finiteA⟩
  · rw [Category.assoc,Category.assoc,show l ≫ g ≫ a = r ≫ f.hom from agree,IsIso.inv_hom_id_assoc]
  · rw [Category.assoc,Category.assoc,overG,← Category.assoc l,
      show l ≫ b = r ≫ f.domain.ι from pullback.condition,Category.assoc,IsIso.inv_hom_id_assoc]

local elab "punctureImageDim%" : term =>
  Lean.Meta.mkConstWithFreshMVarLevels (Lean.mkPrivateNameCore
    `FanoThreefolds.PanelEResidualRegularFirstMember `FanoThreefolds.PanelE.smallDimension)

local elab "punctureBeforeFinite%" : term =>
  Lean.Meta.mkConstWithFreshMVarLevels (Lean.mkPrivateNameCore
    `FanoThreefolds.PanelEResidualRegularFirstMember `FanoThreefolds.PanelE.dominantBeforeFinite)

/-- On a proper integral S₂ surface the complete residual system with curve
image is a pencil of degree at least its projective dimension, provided the
punctures of its domain are regular. -/
theorem residualPuncture_oneDimensional_pencil {k : Type u} [Field k] [IsAlgClosed k]
    {S : Scheme.{u}} [S.Over (Spec (.of k))]
    [IsVariety k (S ↘ Spec (.of k))] [IsProper (S ↘ Spec (.of k))] [IsLocallyNoetherian S]
    (ds : topologicalKrullDim S = 2) (s2 : HasPropertySk S 2)
    (van : Subsingleton (cohomologyOverField k (S ↘ Spec (.of k)) (SheafOfModules.unit S.ringCatSheaf) 1))
    (U : S.Opens) (live : (U : Set S).Nonempty) (finiteU : ((U : Set S)ᶜ).Finite)
    (regularU : ∀ x : S, x ∉ U → IsRegularLocalRing (S.presheaf.stalk x))
    (big : ∀ x : S, x ∉ U → (2 : ℕ∞) ≤ codimension (IrreducibleCloseds.closureSingleton x))
    (M : S.Modules) [Stacks.Ample.IsInvertibleModule S M] {n : ℕ} (hn : 2 ≤ n)
    (v : Module.Basis (Fin (n+1)) k Γ(M,⊤)) :
    letI : U.toScheme.Over (Spec (.of k)) := ⟨U.ι ≫ S ↘ Spec (.of k)⟩
    let L := (Scheme.Modules.pullback U.ι).obj M
    letI := isInvertible_pullbackObj U.ι M
    let b (i : Fin (n+1)) := pullbackGlobalSections U.ι M (v i)
    ∀ free : ⨆ c : Fin (n+1) → k, nonvanishingOpen U.toScheme L (systemSection b c) = ⊤,
      topologicalKrullDim (Set.range (morphismOfGeneratingSections k (Fin (n+1) → k) L (systemSection b) free)) < 2 →
      ∃ (h : U.toScheme ⟶ AlgebraicGeometry.Proj (polyGrading k 1)) (m : ℕ), IsDominant h ∧
        h ≫ projToSpecCoeff k 1 = U.ι ≫ S ↘ Spec (.of k) ∧ n ≤ m ∧
        Nonempty ((Scheme.Modules.pullback h).obj (twistingSheaf (polyGrading k 1) (m : ℤ)) ≅ L) := by
  classical
  let p := S ↘ Spec (.of k)
  letI : IsIntegral S := (inferInstance : IsVariety k p).toIsIntegral
  letI : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace p
  letI : IsNoetherian S := {}
  letI : NoetherianSpace U.toScheme := NoetherianSpace.set (U : Set S)
  letI : U.toScheme.Over (Spec (.of k)) := ⟨U.ι ≫ p⟩
  letI : Nonempty U.toScheme := ⟨⟨_,live.choose_spec⟩⟩
  letI : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  letI : IsVariety k (U.toScheme ↘ Spec (.of k)) :=
    (show IsVariety k (U.ι ≫ p) from { toIsIntegral := inferInstance })
  let L := (Scheme.Modules.pullback U.ι).obj M
  letI := isInvertible_pullbackObj U.ι M
  let b (i : Fin (n+1)) := pullbackGlobalSections U.ι M (v i)
  refine fun free small => ?_
  let basis := Pi.basisFun k (Fin (n+1))
  let φ := morphismOfGeneratingSections k (Fin (n+1) → k) L (systemSection b) free
  let j := projectedGeneratedMap basis L (systemSection b) free
  let T := MMP.Threefold.Bridges.twistOne k n
  let P := AlgebraicGeometry.Proj (polyGrading k n)
  let pP := projToSpecCoeff k n
  letI : IsProper pP := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k n
  have jover : j ≫ pP = U.toScheme ↘ Spec (.of k) := by
    change j ≫ projToSpecCoeff k n = _
    rw [Stacks.ProjectiveCohomology.projToSpecCoeff_eq_projModelToSpec]
    exact projectedGeneratedMap_over basis L (systemSection b) free
  letI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian pP
  letI : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace pP
  letI : IsNoetherian P := {}
  letI : IsLocallyNoetherian U.toScheme := LocallyOfFiniteType.isLocallyNoetherian (U.toScheme ↘ Spec (.of k))
  letI : CompactSpace U.toScheme := QuasiCompact.compactSpace_of_compactSpace (U.toScheme ↘ Spec (.of k))
  letI : IsNoetherian U.toScheme := {}
  letI : LocallyOfFiniteType j := by
    apply LocallyOfFiniteType.of_comp (f := j) (g := pP)
    rw [jover]
    infer_instance
  let i := j.imageι
  let f := j.toImage
  let q := i ≫ pP
  letI : j.image.Over (Spec (.of k)) := ⟨q⟩
  letI : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion j.ker.subschemeι)
  letI : IsProper q := inferInstanceAs (IsProper (i ≫ pP))
  letI : IsProper (j.image ↘ Spec (.of k)) := inferInstanceAs (IsProper q)
  letI : IsIntegral j.image := Stacks.Chow.isIntegral_image j
  letI : IsDominant f := inferInstanceAs (IsDominant j.toImage)
  have fac : f ≫ i = j := j.toImage_imageι
  have fover : f ≫ q = U.ι ≫ p := (Category.assoc f i pP).symm.trans ((congrArg (· ≫ pP) fac).trans jover)
  have ind : LinearIndependent k (pulledSystem j) := residualGenerated_coordinates_independent U.ι rfl M v
    (residualPuncture_sections p s2 U big M).injective free
  have indI := residualFactor_independent f fover i (fac.symm ▸ ind)
  have dy : topologicalKrullDim j.image = 1 := by
    apply punctureImageDim% _ (residualImage_positive_dimension (by omega : 0 < n) i indI)
    have ri : Set.range i = closure (Set.range j) := j.ker.range_subschemeι.trans j.support_ker
    have dimI := topologicalKrullDim_range_eq i
    rw [← dimI,ri]
    have d := residualClosureImageDimension pP j
    apply lt_of_le_of_lt d
    let e := projectiveSpaceOfModuleIsoProjMvPolynomial basis
    change topologicalKrullDim (Set.range ((e.hom : _ → _) ∘ (φ : _ → _))) < 2
    rw [Set.range_comp]
    have eq := (e.hom.homeomorph.image (Set.range φ)).isHomeomorph.topologicalKrullDim_eq _
    exact eq ▸ (show topologicalKrullDim (Set.range φ) < 2 from small)
  let part : S.PartialMap j.image := ⟨U,U.isOpen.dense live,f⟩
  letI : part.IsOver (Spec (.of k)) := ⟨fover⟩
  letI : IsDominant part.hom := inferInstanceAs (IsDominant f)
  obtain ⟨h,a,facH,hK,_,finite⟩ := residualPuncture_partial_factors (k := k) ds van dy part finiteU regularU
  letI : IsFinite a := finite
  change h ≫ a = f at facH
  let J := AlgebraicGeometry.Proj (polyGrading k 1)
  letI : J.Over (Spec (.of k)) := ⟨projToSpecCoeff k 1⟩
  letI : IsIntegral J := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 1
  letI : IsDominant (h ≫ a) := facH.symm ▸ (inferInstanceAs (IsDominant f))
  have ht : h ≫ a ≫ i = j := (Category.assoc h a i).symm.trans ((congrArg (· ≫ i) facH).trans fac)
  have indA := residualFactor_independent h hK (a ≫ i) (ht.symm ▸ ind)
  obtain ⟨m,large,⟨tw⟩⟩ := residualRationalImage_degree (by omega : 0 < n) (a ≫ i) indA
  obtain ⟨polar,_⟩ := projectedGeneratedTuple_coordinates L b free
  exact ⟨h,m,punctureBeforeFinite% h a,hK,large,⟨(Scheme.Modules.pullback h).mapIso tw.symm ≪≫
    (Scheme.Modules.pullbackComp h (a ≫ i)).app T ≪≫ (Scheme.Modules.pullbackCongr ht).app T ≪≫ polar⟩⟩

end FanoThreefolds.PanelE

end

section

open CategoryTheory AlgebraicGeometry MonoidalCategory Opposite TopologicalSpace
open Stacks.NonvanishingOpen (nonvanishingOpen)
open Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections (globalSectionsModule morphismOfGeneratingSections)
open MMP.Threefold.Bridges (systemSection)

universe u
namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible globalSectionsModule
@[instance_reducible] noncomputable local instance punctureCurveTensor (S : Scheme.{u}) : MonoidalCategory S.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal S.sheaf.obj S.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

/-- If the residual image of the complete system is a curve, all its regular
punctures are removable as base points under the anticanonical square bound.
In particular the residual system generates on the original surface. -/
theorem residualPuncture_smallSystem_generates {k : Type u} [Field k] [IsAlgClosed k]
    {S : Scheme.{u}} [S.Over (Spec (.of k))] [IsVariety k (S ↘ Spec (.of k))]
    [IsProper (S ↘ Spec (.of k))] [IsLocallyNoetherian S]
    (ds : topologicalKrullDim S = 2) (cm : IsCohenMacaulay S)
    (van : Subsingleton (cohomologyOverField k (S ↘ Spec (.of k)) (SheafOfModules.unit S.ringCatSheaf) 1))
    (G M : S.Modules) [Stacks.Ample.IsInvertibleModule S G] [Stacks.Ample.IsInvertibleModule S M]
    (amp : Scheme.Modules.IsAmple S G) (B : S.IdealSheafData)
    [Stacks.Divisors.IsEffectiveCartierDivisor B] (fixed : M ⊗ Stacks.Divisors.divisorSheaf B ≅ G)
    {n : ℕ} (many : 2 ≤ n) (v : Module.Basis (Fin (n+1)) k Γ(M,⊤))
    (bound : selfIntersectionNumber k (S ↘ Spec (.of k)) (𝟙 S) 2 ds.le G ≤ 2*(n:ℤ)-2) :
    let U := ⨆ a : Γ(M,⊤), nonvanishingOpen S M a
    letI : U.toScheme.Over (Spec (.of k)) := ⟨U.ι ≫ S ↘ Spec (.of k)⟩
    let L := (Scheme.Modules.pullback U.ι).obj M
    letI := isInvertible_pullbackObj U.ι M
    let b (i : Fin (n+1)) := pullbackGlobalSections U.ι M (v i)
    (U : Set S).Nonempty → ((U : Set S)ᶜ).Finite →
      (∀ x : S, x ∉ U → IsRegularLocalRing (S.presheaf.stalk x)) →
      (∀ x : S, x ∉ U → (2 : ℕ∞) ≤ codimension (IrreducibleCloseds.closureSingleton x)) →
      ∀ free : ⨆ c : Fin (n+1) → k, nonvanishingOpen U.toScheme L (systemSection b c) = ⊤,
      topologicalKrullDim (Set.range (morphismOfGeneratingSections k (Fin (n+1) → k) L (systemSection b) free)) < 2 →
      ∀ x : S, ∃ a : Γ(M,⊤), x ∈ nonvanishingOpen S M a := by
  let p := S ↘ Spec (.of k)
  letI : IsIntegral S := (inferInstance : IsVariety k p).toIsIntegral
  let U := ⨆ a : Γ(M,⊤), nonvanishingOpen S M a
  letI : U.toScheme.Over (Spec (.of k)) := ⟨U.ι ≫ p⟩
  let s2 := (isCohenMacaulay_iff_forall_hasPropertySk S).1 cm 2
  refine fun live finite reg big free dim => ?_
  obtain ⟨h,m,_,_,large,⟨pol⟩⟩ := residualPuncture_oneDimensional_pencil (k := k)
    ds s2 van U live finite reg big M many v free dim
  obtain ⟨N,invN,⟨root⟩,⟨power⟩,_⟩ := residualPuncture_extends_pencil_power p s2 U reg big h (m:ℤ) M pol
  letI : Stacks.Ample.IsInvertibleModule S N := invN
  have avoid (x : S) (codim : codimension (IrreducibleCloseds.closureSingleton x) = 1) :
      ∃ a : Γ(M,⊤), x ∈ nonvanishingOpen S M a := by
    apply Opens.mem_iSup.mp (show x ∈ U from ?_)
    by_contra missing
    have two := big x missing
    rw [codim] at two
    exact (by decide : ¬ (2 : ℕ∞) ≤ 1) two
  have sq := residualPencilRoot_nonpositive_square p ds m (many.trans large) G M N amp B fixed power avoid
    (bound.trans (show 2*(n:ℤ)-2 ≤ 2*(m:ℤ)-2 by omega))
  exact residualPuncture_pencilPower_generates p cm ds U live big h N M root m (by omega) power sq

end FanoThreefolds.PanelE

end

