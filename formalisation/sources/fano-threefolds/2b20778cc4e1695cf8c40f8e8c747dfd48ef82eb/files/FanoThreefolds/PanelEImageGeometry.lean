import FanoThreefolds.PanelEImageTarget
import FanoThreefolds.PanelEGenus
import FanoThreefolds.QuadricsResidualComponents
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.DominantPullback
import FanoThreefolds.IntrinsicReducedPair
import FanoThreefolds.PanelBRestartBoundSmoothSection
import MMP.AlgebraicGeometry.Bertini.FreeSystemIrreducible

section

open AlgebraicGeometry CategoryTheory Opposite
universe u

namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible

/-- The elementary bound on the complete linear system of a possibly singular
integral curve, deduced from the scheme length of a regular section divisor. -/
private theorem curve_sectionRank_le_degree_add_one {k : Type u} [Field k] [IsAlgClosed k]
    {C : Scheme.{u}} [IsIntegral C] (s : C ⟶ Spec (.of k)) [IsProper s]
    (dim : topologicalKrullDim C ≤ 1) (M : C.Modules) [Stacks.Ample.IsInvertibleModule C M]
    (nonneg : 0 ≤ invertibleCurveDegree k s dim M) :
    (Module.finrank k (globalSectionsOverField k s M) : ℤ) ≤ invertibleCurveDegree k s dim M + 1 := by
  by_cases h : Module.finrank k (globalSectionsOverField k s M) = 0
  · rw [h]
    omega
  letI : Nontrivial (globalSectionsOverField k s M) :=
    Module.nontrivial_of_finrank_pos (R := k) (Nat.pos_of_ne_zero h)
  obtain ⟨a, ha⟩ := exists_ne (0 : globalSectionsOverField k s M)
  let t := Stacks.SheafOfModules.sectionsOfTop M (a : Γ(M, ⊤))
  have ht : t.eval (op ⊤) = a := Stacks.SheafOfModules.sectionsOfTop_eval_top M _
  have rank := residualSections_le_restriction_add_one s M (a : Γ(M, ⊤)) ha
  have eq := invertibleCurveDegree_eq_finrank_cohomologyOverField_zero_zeroScheme k s dim M t
    (ht.trans_ne ha) (forall_finiteDimensional_cohomologyOverField_unit k s)
  rw [ht] at eq
  dsimp only at rank
  rw [finrank_globalSectionsOverField k ((zeroScheme C M a).subschemeι ≫ s)
    ((Scheme.Modules.pullback (zeroScheme C M a).subschemeι).obj M)] at rank
  omega

/-- Two actual integral members of a polarized integral threefold suffice
to bound its complete section space by the hyperplane degree plus three. -/
theorem sectionRank_le_cube_add_three_of_integral_cuts {k : Type u} [Field k] [IsAlgClosed k]
    {Y : Scheme.{u}} [IsIntegral Y] (p : Y ⟶ Spec (.of k)) [IsProper p]
    (dy : topologicalKrullDim Y = 3) (L : Y.Modules) [Stacks.Ample.IsInvertibleModule Y L]
    (ample : Scheme.Modules.IsAmple Y L) (t : L.sections) (ht : t.eval (op ⊤) ≠ 0) :
    let D := zeroScheme Y L (t.eval (op ⊤))
    let G := (Scheme.Modules.pullback D.subschemeι).obj L
    letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj _ _
    IsIntegral D.subscheme →
    ∀ (b : G.sections), b.eval (op ⊤) ≠ 0 →
      IsIntegral (zeroScheme D.subscheme G (b.eval (op ⊤))).subscheme →
      (Module.finrank k (globalSectionsOverField k p L) : ℤ) ≤
        selfIntersectionNumber k p (𝟙 Y) 3 dy.le L + 3 := by
  intro D G hD b hb hC
  letI : IsIntegral D.subscheme := hD
  let i := D.subschemeι
  let s := i ≫ p
  letI : IsClosedImmersion i := IsClosedImmersion.instSubschemeι D
  letI : IsProper s := inferInstanceAs (IsProper (D.subschemeι ≫ p))
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i L
  have rt := isRegularSection_of_eval_top_ne_zero L t ht
  letI effD : Stacks.Divisors.IsEffectiveCartierDivisor D :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection Y L t).2 rt
  have dimD := topologicalKrullDim_subscheme_of_isEffectiveCartierDivisor k p D effD (d := 2) dy
  have cutD := intersectionNumber_eq_of_isEffectiveCartierDivisor k p (𝟙 Y) 2 dy.le
    (fun _ => L) D dimD.le (((Scheme.Modules.pullbackId Y).app L) ≪≫
      invertibleSheafIsoZeroSchemeOfIsRegularSection L t rt)
  have first : selfIntersectionNumber k p (𝟙 Y) 3 dy.le L =
      intersectionNumber k p i 2 dimD.le (fun _ => L) := by
    change intersectionNumber k p (𝟙 Y) (2 + 1) dy.le (fun _ => L) =
      intersectionNumber k p D.subschemeι 2 dimD.le (fun _ => L)
    simpa only [Category.comp_id] using cutD
  let C := zeroScheme D.subscheme G (b.eval (op ⊤))
  let j := C.subschemeι
  let q := j ≫ s
  let N := (Scheme.Modules.pullback j).obj G
  letI : IsIntegral C.subscheme := hC
  letI : IsClosedImmersion j := IsClosedImmersion.instSubschemeι C
  letI : IsProper q := inferInstanceAs (IsProper (C.subschemeι ≫ s))
  letI : Stacks.Ample.IsInvertibleModule C.subscheme N := isInvertible_pullbackObj j G
  have rb := isRegularSection_of_eval_top_ne_zero G b hb
  letI effC : Stacks.Divisors.IsEffectiveCartierDivisor C :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection D.subscheme G b).2 rb
  have dimC := topologicalKrullDim_subscheme_of_isEffectiveCartierDivisor k s C effC (d := 1) dimD
  have cutC := intersectionNumber_eq_of_isEffectiveCartierDivisor k p i 1 dimD.le (fun _ => L)
    C dimC.le (invertibleSheafIsoZeroSchemeOfIsRegularSection G b rb)
  let E := (Scheme.Modules.pullback (j ≫ i)).obj L
  letI : Stacks.Ample.IsInvertibleModule C.subscheme E := isInvertible_pullbackObj _ _
  have baseCongr (p₁ p₂ : C.subscheme ⟶ Spec (.of k)) [IsProper p₁] [IsProper p₂]
      (h : p₁ = p₂) : invertibleCurveDegree k p₁ dimC.le E = invertibleCurveDegree k p₂ dimC.le E := by
    cases h
    rfl
  have last : invertibleCurveDegree k q dimC.le N = selfIntersectionNumber k p (𝟙 Y) 3 dy.le L := calc
    invertibleCurveDegree k q dimC.le N = invertibleCurveDegree k q dimC.le E :=
      invertibleCurveDegree_eq_of_iso k q dimC.le ((Scheme.Modules.pullbackComp j i).app L)
    _ = invertibleCurveDegree k ((j ≫ i) ≫ p) dimC.le E :=
      baseCongr q ((j ≫ i) ≫ p) (Category.assoc j i p).symm
    _ = intersectionNumber k p (j ≫ i) 1 dimC.le (fun _ => L) :=
      (intersectionNumber_one_eq_invertibleCurveDegree k p (j ≫ i) dimC.le L).symm
    _ = _ := cutC.symm.trans first.symm
  have zero := selfIntersectionNumber_pos k p (𝟙 Y) 3 dy L ample
  have nonneg : 0 ≤ invertibleCurveDegree k q dimC.le N := by rw [last]; exact zero.le
  have curve := curve_sectionRank_le_degree_add_one q dimC.le N nonneg
  rw [last] at curve
  have one : Module.finrank k (globalSectionsOverField k p L) ≤
      Module.finrank k (globalSectionsOverField k s G) + 1 :=
    residualSections_le_restriction_add_one p L _ ht
  have two : Module.finrank k (globalSectionsOverField k s G) ≤
      Module.finrank k (globalSectionsOverField k q N) + 1 :=
    residualSections_le_restriction_add_one s G _ hb
  omega

/-- For the finite complete system onto its three-dimensional image, the
image degree times the actual function-field degree is twice the section rank minus six. -/
theorem anticanonicalImage_degree_product {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X Y : Scheme.{u}} (s : X ⟶ Spec (.of k)) [v : IsProjectiveVariety k s] [Smooth s]
    [IsIntegral X] (dx : topologicalKrullDim X = 3)
    (p : Y ⟶ Spec (.of k)) [IsProper p] [IsIntegral Y] (dy : topologicalKrullDim Y = 3)
    (f : X ⟶ Y) [IsDominant f] [LocallyOfFiniteType f] (hf : f ≫ p = s)
    (L : Y.Modules) [Stacks.Ample.IsInvertibleModule Y L]
    (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (pol : (Scheme.Modules.pullback f).obj L ≅ H)
    (anti : H ≅ sheafDual (canonicalBundle s)) (ample : Scheme.Modules.IsAmple X H) :
    (degreeOver f : ℤ) * selfIntersectionNumber k p (𝟙 Y) 3 dy.le L =
      2 * (Module.finrank k (globalSectionsOverField k s H) : ℤ) - 6 := by
  letI : Stacks.Ample.IsInvertibleModule X ((Scheme.Modules.pullback f).obj L) :=
    isInvertible_pullbackObj f L
  have pull := selfIntersectionNumber_pullback_of_isDominant k s p f hf 3 dx dy L
  have polcube := intersectionNumber_eq_of_forall_iso k s (𝟙 X) 3 dx.le
    (fun _ => (Scheme.Modules.pullback f).obj L) (fun _ => H) (fun _ => ⟨pol⟩)
  exact pull.symm.trans (polcube.trans (anticanonicalVolume_eq_twice_sections_sub_six s dx H anti ample))

/-- Every restricted linear form on a complete system factors through the
restriction to its image, with the functorial comparison of pullback sheaves. -/
theorem surjective_sectionPullback_toImage_of_comp {X Y P : Scheme.{u}}
    (f : X ⟶ Y) (i : Y ⟶ P) (M : P.Modules)
    (complete : Function.Surjective (pullbackSectionTop (f ≫ i) M)) :
    Function.Surjective (pullbackSectionTop f ((Scheme.Modules.pullback i).obj M)) := by
  let e := (Scheme.Modules.pullbackComp f i).app M
  intro y
  obtain ⟨x, hx⟩ := complete (e.hom.app ⊤ y)
  exact ⟨pullbackSectionTop i M x, (pullbackSectionTop_comp f i M x).symm.trans
    ((congrArg (e.inv.app ⊤) hx).trans (Scheme.Modules.app_inv_app e ⊤ y))⟩

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.AlgebraicGeometry.ProjBaseChange (polynomialComparison)
open Stacks.AmpleProjectiveImmersion (projectiveSpaceTwistingSheaf)
open Stacks.ProjectiveSpaceModuli Stacks.ProjectiveFromSections
open Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections (globalSectionsModule morphismOfGeneratingSections)
open Stacks.AlgebraicGeometry.ProjectiveSpaceCoordinateSquare
open MMP.Threefold.Bridges (systemSection coefficientPoint coefficientSpace)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

universe u
namespace FanoThreefolds.PanelE

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] globalSectionsModule recognitionDivisorInvertible MvPolynomial.gradedAlgebra

private theorem bertini_coefficientOpen {k : Type u} [Field k] {n : ℕ}
    (U : (coefficientSpace k n).Opens) (nonempty : (U : Set (coefficientSpace k n)).Nonempty) :
    ∃ Q : MvPolynomial (Fin (n + 1)) k, Q ≠ 0 ∧
      ∀ c : Fin (n + 1) → k, MvPolynomial.eval c Q ≠ 0 → coefficientPoint c ∈ U := by
  obtain ⟨x, hx⟩ := nonempty
  obtain ⟨_, ⟨Q, rfl⟩, hxQ, le⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx U.isOpen
  refine ⟨Q, ?_, fun c hc => le ?_⟩
  · rintro rfl
    exact (PrimeSpectrum.mem_basicOpen 0 x).mp hxQ (Ideal.zero_mem _)
  · change Q ∉ RingHom.ker (MvPolynomial.eval c)
    rwa [RingHom.mem_ker]

/-- Choose an actual nonzero regular, integral member over the original field
of a free system whose associated map has image of dimension at least two. -/
private theorem exists_integral_system_member {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsVariety k (X ↘ Spec (.of k))]
    (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H] {n : ℕ}
    (a : Fin (n + 1) → Γ(H, ⊤))
    (hs : ⨆ c : Fin (n + 1) → k,
      Stacks.NonvanishingOpen.nonvanishingOpen X H (systemSection (k := k) a c) = ⊤)
    (hd : 2 ≤ topologicalKrullDim
      (Set.range (morphismOfGeneratingSections k (Fin (n + 1) → k) H (systemSection a) hs))) :
    ∃ t : H.sections, t.eval (op ⊤) ≠ 0 ∧
      IsRegularSection X.sheaf.obj X.ringCatSheaf.property t ∧
      IsIntegral (zeroScheme X H (t.eval (op ⊤))).subscheme := by
  classical
  letI : Nonempty (coefficientSpace k n) := ⟨coefficientPoint 0⟩
  letI : IsIntegral X := (inferInstance : IsVariety k (X ↘ Spec (.of k))).toIsIntegral
  obtain ⟨U, dense, good⟩ :=
    (MMP.Threefold.Bridges.exists_dense_open_geometricallyIntegral_zeroScheme a hs hd).1
  obtain ⟨Q, hQ, inU⟩ := bertini_coefficientOpen (k := k) (n := n) U
    (show (U : Set (coefficientSpace k n)).Nonempty from dense.nonempty)
  have proper : LinearMap.ker (systemSection (k := k) a) ≠ ⊤ := by
    intro eq
    let x : X := Classical.choice (inferInstance : Nonempty X)
    have hx : x ∈ ⨆ c : Fin (n + 1) → k,
        Stacks.NonvanishingOpen.nonvanishingOpen X H (systemSection (k := k) a c) := by
      rw [hs]; trivial
    obtain ⟨c, hc⟩ := Opens.mem_iSup.mp hx
    have mem : c ∈ LinearMap.ker (systemSection (k := k) a) := eq ▸ Submodule.mem_top
    have h0 := LinearMap.mem_ker.mp mem
    have nonvan := (Stacks.NonvanishingSpelling.mem_nonvanishingOpen_iff X H _ x).mp hc
    rw [h0, map_zero] at nonvan
    exact nonvan (Submodule.zero_mem _)
  obtain ⟨c, hQc, avoid⟩ := fixedReducedPair_coefficientAvoidance Q hQ
    (fun _ : Unit => LinearMap.ker (systemSection (k := k) a)) (fun _ => proper)
  let t := Stacks.SheafOfModules.sectionsOfTop H (systemSection (k := k) a c)
  have ev := Stacks.SheafOfModules.sectionsOfTop_eval_top H (systemSection (k := k) a c)
  have nz : t.eval (op ⊤) ≠ 0 := ev.trans_ne fun h => avoid () (LinearMap.mem_ker.mpr h)
  exact ⟨t, nz, isRegularSection_of_eval_top_ne_zero H t nz,
    (congrArg (fun h : Γ(H, ⊤) => IsIntegral (zeroScheme X H h).subscheme) ev).mpr
      (good c (inU c hQc)).2⟩


/-- A geometrically integral polarized embedded variety of dimension at least
two has an actual nonzero regular member of the given sheaf with integral zero
scheme over the original field. The embedding need not use the complete system. -/
private theorem exists_integral_embedded_member {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsVariety k s]
    (d : 2 ≤ topologicalKrullDim X) (H : X.Modules)
    [Stacks.Ample.IsInvertibleModule X H] {n : ℕ}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k n)) [IsClosedImmersion j]
    (triangle : j ≫ projToSpecCoeff k n = s)
    (pol : (Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading k n) 1) ≅ H) :
    ∃ t : H.sections, t.eval (op ⊤) ≠ 0 ∧
      IsRegularSection X.sheaf.obj X.ringCatSheaf.property t ∧
      IsIntegral (zeroScheme X H (t.eval (op ⊤))).subscheme := by
  classical
  letI : X.Over (Spec (.of k)) := ⟨s⟩
  letI : IsVariety k (X ↘ Spec (.of k)) := inferInstanceAs (IsVariety k s)
  let S := Spec (.of k)
  let m := (polynomialComparison k n).iso
  let g := j ≫ m.inv
  let M := projectiveSpaceTwistingSheaf n S
  let T := pullbackTuple g (universalTupleOver n S)
  let e₀ : (Scheme.Modules.pullback m.inv).obj M ≅ twistingSheaf (polyGrading k n) 1 :=
    (Scheme.Modules.pullbackCongr
      (Stacks.ProjectiveCohomology.polynomialComparison_iso_inv k n)).app _ ≪≫
        Stacks.ProjectiveCohomology.pullbackProjModelIsoHomTwistOverIso k n 1
  let e : (Scheme.Modules.pullback g).obj M ≅ H :=
    (Scheme.Modules.pullbackComp j m.inv).symm.app _ ≪≫ (Scheme.Modules.pullback j).mapIso e₀ ≪≫ pol
  let a (i : Fin (n + 1)) : Γ(H, ⊤) := e.hom.app ⊤ (T.coord i)
  letI : Stacks.Ample.IsInvertibleModule X T.bundle := T.isInvertible
  have gen : GeneratesStalks a := Stacks.ProductFamilyTwist.generatesStalks_congr
    (show T.bundle ≅ H from e) T.generates
  have single (i : Fin (n + 1)) : systemSection (k := k) a (Pi.single i 1) = a i := by
    simp [systemSection, Fintype.linearCombination_apply_single]
  have hs : ⨆ c : Fin (n + 1) → k,
      Stacks.NonvanishingOpen.nonvanishingOpen X H (systemSection (k := k) a c) = ⊤ := by
    refine eq_top_iff.mpr fun x _ => ?_
    obtain ⟨i, hi⟩ := exists_mem_nvCover_of_generatesStalks a gen x
    exact Opens.mem_iSup.mpr ⟨Pi.single i 1, by rwa [single]⟩
  let b := Pi.basisFun k (Fin (n + 1))
  let ψ := systemSection (k := k) a
  have bi (i : Fin (n + 1)) : basisSections b ψ i = a i := by
    simpa only [basisSections, b, Pi.basisFun_apply, ψ] using single i
  have hg : g ≫ pullback.fst (terminal.from S) (terminal.from (projectiveSpaceAtUniverse.{u} n)) = s := by
    rw [← Stacks.ProjectiveSpaceChartRatio.polynomialComparison_iso_hom_comp_projToSpecCoeff k n]
    simpa [g, m] using triangle
  let φ := morphismOfGeneratingSections k (Fin (n + 1) → k) H ψ hs
  let E := (Over.forget _).mapIso (AlgebraicGeometry.basisProjectiveSpaceOfModuleIso b)
  have between : φ ≫ E.hom = g :=
    (morphismOfGeneratingSections_comp_basisProjectiveSpaceOfModuleIso b ψ hs).trans
      (((eq_toProjectiveSpaceOver_iff (basisSections b ψ) (generatesStalks_basisSections b ψ hs) s g).mpr
        ⟨hg, e, fun i => (bi i).symm⟩).symm)
  haveI : IsClosedImmersion φ := by
    rw [(Iso.eq_comp_inv E).mpr between]
    exact inferInstanceAs (IsClosedImmersion ((j ≫ m.inv) ≫ E.inv))
  exact exists_integral_system_member H a hs (by
    change 2 ≤ topologicalKrullDim (Set.range φ)
    rw [topologicalKrullDim_range_eq φ]
    exact d)


/-- The usual lower bound for the degree of the image of a projective
embedding in dimension three, expressed for the complete space of sections.
The two integral hyperplanes are chosen over the original field. -/
theorem sectionRank_le_cube_add_three_of_closedImmersion {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {Y : Scheme.{u}} [IsIntegral Y] (p : Y ⟶ Spec (.of k)) [IsProper p]
    (dy : topologicalKrullDim Y = 3) (L : Y.Modules) [Stacks.Ample.IsInvertibleModule Y L]
    {m : ℕ} (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k m)) [IsClosedImmersion i]
    (hi : i ≫ projToSpecCoeff k m = p)
    (pol : (Scheme.Modules.pullback i).obj (twistingSheaf (polyGrading k m) 1) ≅ L) :
    (Module.finrank k (globalSectionsOverField k p L) : ℤ) ≤
      selfIntersectionNumber k p (𝟙 Y) 3 dy.le L + 3 := by
  let P := AlgebraicGeometry.Proj (polyGrading k m)
  let T : P.Modules := twistingSheaf (polyGrading k m) 1
  letI : Stacks.Ample.IsInvertibleModule P T :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf _
      (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k m) 1
  letI : Stacks.Ample.IsInvertibleModule Y ((Scheme.Modules.pullback i).obj T) :=
    isInvertible_pullbackObj i T
  letI : AlgebraicGeometry.IsVariety k p := { toIsIntegral := inferInstance }
  have ampleT := (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple P T).2
    (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k m)
  have ampleL : Scheme.Modules.IsAmple Y L := Scheme.Modules.isAmple_of_iso pol
    (Scheme.Modules.isAmple_modulePullback_of_isClosedImmersion i T ampleT)
  have dimY : (2 : WithBot ℕ∞) ≤ topologicalKrullDim Y := by rw [dy]; decide
  obtain ⟨t, ht, reg, integral⟩ := exists_integral_embedded_member p dimY L i hi pol
  let D := zeroScheme Y L (t.eval (op ⊤))
  let v := D.subschemeι
  let s := v ≫ p
  let G : D.subscheme.Modules := (Scheme.Modules.pullback v).obj L
  letI : IsIntegral D.subscheme := integral
  letI : IsClosedImmersion v := IsClosedImmersion.instSubschemeι D
  letI : IsProper s := inferInstanceAs (IsProper (D.subschemeι ≫ p))
  letI : AlgebraicGeometry.IsVariety k s := { toIsIntegral := inferInstance }
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj v L
  let eff : Stacks.Divisors.IsEffectiveCartierDivisor D :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection Y L t).2 reg
  have dimD := topologicalKrullDim_subscheme_of_isEffectiveCartierDivisor k p D eff (d := 2) dy
  have tri : (v ≫ i) ≫ projToSpecCoeff k m = s :=
    (Category.assoc v i _).trans (congrArg (v ≫ ·) hi)
  let pp : (Scheme.Modules.pullback (v ≫ i)).obj T ≅ G :=
    (Scheme.Modules.pullbackComp v i).symm.app T ≪≫ (Scheme.Modules.pullback v).mapIso pol
  obtain ⟨b, hb, _, intact⟩ := exists_integral_embedded_member s dimD.ge G (v ≫ i) tri pp
  exact sectionRank_le_cube_add_three_of_integral_cuts p dy L ampleL t ht integral b hb intact

/-- The function-field degree onto a genuine three-dimensional image of the
complete anticanonical system is at most two. The image may be singular. -/
theorem anticanonicalImage_degreeOver_le_two {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (p : Y ⟶ Spec (.of k)) [IsProper p] (dy : topologicalKrullDim Y = 3)
    {m : ℕ} (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k m)) [IsClosedImmersion i]
    (hi : i ≫ projToSpecCoeff k m = p) (f : X ⟶ Y) [IsDominant f] [IsFinite f]
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s] (dx : topologicalKrullDim X = 3)
    (hf : f ≫ p = s) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (anti : H ≅ sheafDual (canonicalBundle s)) (ample : Scheme.Modules.IsAmple X H)
    (pol : (Scheme.Modules.pullback (f ≫ i)).obj (twistingSheaf (polyGrading k m) 1) ≅ H)
    (complete : Function.Surjective (pullbackSectionTop (f ≫ i) (twistingSheaf (polyGrading k m) 1))) :
    degreeOver f ≤ 2 := by
  subst s
  let P := AlgebraicGeometry.Proj (polyGrading k m)
  let T : P.Modules := twistingSheaf (polyGrading k m) 1
  let L : Y.Modules := (Scheme.Modules.pullback i).obj T
  let A : X.Modules := (Scheme.Modules.pullback f).obj L
  letI : Stacks.Ample.IsInvertibleModule P T :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf _
      (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k m) 1
  letI : Stacks.Ample.IsInvertibleModule Y L := isInvertible_pullbackObj i T
  letI : Stacks.Ample.IsInvertibleModule X A := isInvertible_pullbackObj f L
  let e : A ≅ H := (Scheme.Modules.pullbackComp f i).app T ≪≫ pol
  have prod := anticanonicalImage_degree_product (f ≫ p) dx p dy f rfl L H e anti ample
  let S := recognitionRestriction p L f
  letI : L.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k p L
  letI := recognitionSectionsFinite p L
  have onto : Function.Surjective S := surjective_sectionPullback_toImage_of_comp f i T complete
  have bound := LinearMap.finrank_le_finrank_of_surjective (f := S) onto
  have same : Module.finrank k (globalSectionsOverField k (f ≫ p) A) =
      Module.finrank k (globalSectionsOverField k (f ≫ p) H) :=
    (finrank_globalSectionsOverField k (f ≫ p) A).trans ((finrank_cohomologyOverField_eq_of_iso
      k (f ≫ p) e 0).trans (finrank_globalSectionsOverField k (f ≫ p) H).symm)
  change Module.finrank k (globalSectionsOverField k (f ≫ p) A) ≤
    Module.finrank k (globalSectionsOverField k p L) at bound
  rw [same] at bound
  have Ybound := sectionRank_le_cube_add_three_of_closedImmersion p dy L i hi (Iso.refl L)
  have ampleT := (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple P T).2
    (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k m)
  have positive := selfIntersectionNumber_pos k p (𝟙 Y) 3 dy L
    (Scheme.Modules.isAmple_modulePullback_of_isClosedImmersion i T ampleT)
  by_contra h
  have three : (3 : ℤ) ≤ (degreeOver f : ℤ) := by exact_mod_cast (show 3 ≤ degreeOver f by omega)
  have gap := mul_le_mul_of_nonneg_right three positive.le
  omega

end FanoThreefolds.PanelE

end
