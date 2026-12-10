import FanoThreefolds.PanelEExtensionAcrossFibre
import FanoThreefolds.PanelEProjectedBertini
import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionIntegral
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.Equidimensional
import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceCoordinateSquare
import StacksFrontier.AlgebraicGeometry.ProjMapTwistDegreeSection.Basic
import StacksFrontier.AlgebraicGeometry.NonvanishingPullback.GlobalSections
import FanoThreefolds.PanelEIntegralCurveCanonical
import FanoThreefolds.PanelECanonicalSeparation

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections (globalSectionsModule)
open MMP.Threefold.Bridges

universe u

namespace FanoThreefolds.PanelE

attribute [local instance] globalSectionsModule recognitionDivisorInvertible MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem cutOpenMap {V X : Scheme.{u}} (r : V ⟶ X) [IsOpenImmersion r]
    (I : X.IdealSheafData) (J : V.IdealSheafData) (eq : I.comap r = J) :
    ∃ j : J.subscheme ⟶ I.subscheme, IsOpenImmersion j ∧
      j ≫ I.subschemeι = J.subschemeι ≫ r ∧ Set.range j = I.subschemeι ⁻¹' Set.range r := by
  subst J
  let e := I.comapIso r
  let j := e.hom ≫ pullback.snd r I.subschemeι
  refine ⟨j, inferInstanceAs (IsOpenImmersion (e.hom ≫ pullback.snd r I.subschemeι)), ?_,?_⟩
  · change (e.hom ≫ pullback.snd r I.subschemeι) ≫ I.subschemeι = _
    rw [Category.assoc,← pullback.condition,← Category.assoc]
    exact congrArg (· ≫ r) (I.comapIso_hom_fst r)
  · exact (e.hom.surjective.range_comp (pullback.snd r I.subschemeι)).trans
      (Scheme.Pullback.range_snd r I.subschemeι)

private theorem cutClosedOutside {V X Z T : Scheme.{u}}
    {r : V ⟶ X} {i : Z ⟶ X} [IsClosedImmersion i] {j : T ⟶ Z}
    (range : Set.range j = i ⁻¹' Set.range r)
    (closed : ∀ x : X, x ∉ Set.range r → IsClosed ({x} : Set X)) :
    ∀ z : Z, z ∉ Set.range j → IsClosed ({z} : Set Z) := by
  intro z hz
  rw [range] at hz
  have h := (closed (i z) hz).preimage i.continuous
  have eq : i ⁻¹' ({i z} : Set X) = {z} := by
    ext w
    exact i.isClosedEmbedding.injective.eq_iff
  exact eq ▸ h

/-- Two members of the supplied original linear system cut an integral Cartier
curve, and it meets the chosen open. The comparison premise says exactly which
original hyperplane ideal gives each member of the free subsystem on `U`.
Only closed points may be missing from `U`; no jet condition is imposed there. -/
theorem exists_original_integral_projected_pair
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsVariety k (X ↘ Spec (.of k))] [Smooth (X ↘ Spec (.of k))]
    (dimX : RelativeDimension (X ↘ Spec (.of k)) 3)
    (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H] {n : ℕ}
    (s : Fin (n+1) → Γ(H,⊤)) (U : X.Opens) (closed : ∀ x : X, x ∉ U → IsClosed ({x} : Set X))
    (g : U.toScheme ⟶ AlgebraicGeometry.Proj (polyGrading k n))
    (triangle : g ≫ Stacks.ProjectiveCohomology.projModelToSpec k n = U.ι ≫ X ↘ Spec (.of k))
    (present : ∀ a : Fin (n+1) → k, (zeroScheme X H (systemSection s a)).comap U.ι =
      hyperplaneSection g a)
    (dim : topologicalKrullDim (closure (Set.range g)) = 3)
    (V : U.toScheme.Opens) (nonempty : (V : Set U.toScheme).Nonempty) :
    ∃ a b : Fin (n+1) → k,
      let v := systemSection s a
      let D := zeroScheme X H v
      let G := (Scheme.Modules.pullback D.subschemeι).obj H
      letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj _ _
      let w := pullbackGlobalSections D.subschemeι H (systemSection s b)
      let C := zeroScheme D.subscheme G w
      v ≠ 0 ∧ IsIntegral D.subscheme ∧ Stacks.Divisors.IsEffectiveCartierDivisor D ∧
      w ≠ 0 ∧ IsIntegral C.subscheme ∧ Stacks.Divisors.IsEffectiveCartierDivisor C ∧
      ∃ z : C.subscheme, D.subschemeι (C.subschemeι z) ∈ U.ι '' (V : Set U.toScheme) := by
  classical
  let p := X ↘ Spec (.of k)
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  letI : IsNoetherian X := {}
  letI : IsIntegral X := (inferInstance : IsVariety k p).toIsIntegral
  letI : Nonempty U.toScheme := ⟨nonempty.choose⟩
  letI : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  letI : U.toScheme.Over (Spec (.of k)) := ⟨U.ι ≫ p⟩
  letI : IsVariety k (U.toScheme ↘ Spec (.of k)) :=
    (show IsVariety k (U.ι ≫ p) from { toIsIntegral := inferInstance })
  obtain ⟨a,b,_,_,intDU,intCU,properD,properC,w₀,hit⟩ :=
    exists_proper_integral_projected_pair_meeting_open g triangle dim V nonempty
  let I := fun c : Fin (n+1) → k => zeroScheme X H (systemSection s c)
  let D := I a
  let E := hyperplaneSection g a
  let F := hyperplaneSection (E.subschemeι ≫ g) b
  have nz : systemSection s a ≠ 0 := by
    intro he
    apply properD
    rw [← present a,he,AlgebraicGeometry.zeroScheme_zero,Scheme.IdealSheafData.comap_bot]
  have hD : Stacks.Divisors.IsEffectiveCartierDivisor D :=
    isEffectiveCartierDivisor_zeroScheme_of_ne_zero H _ nz
  obtain ⟨j, jOpen, tr, jr⟩ := cutOpenMap U.ι D E (present a)
  letI : IsOpenImmersion j := jOpen
  letI : IsIntegral E.subscheme := intDU
  letI : IsIntegral j.opensRange.toScheme := IsIntegral.of_isIso j.isoOpensRange.hom
  have outside : ∀ z : D.subscheme, z ∉ Set.range j → IsClosed ({z} : Set D.subscheme) :=
    cutClosedOutside jr (fun x hx =>
      closed x (fun hxU => hx ⟨(⟨x,hxU⟩ : U.toScheme),rfl⟩))
  have cm := isCohenMacaulay_of_isRegular (isRegular_of_smooth_over_field p)
  letI : IsIntegral D.subscheme := cartier_integral_of_integral_open p 1 dimX cm D hD j.opensRange outside
  let G := (Scheme.Modules.pullback D.subschemeι).obj H
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj _ _
  let w := pullbackGlobalSections D.subschemeι H (systemSection s b)
  let C := zeroScheme D.subscheme G w
  have pull : C = (I b).comap D.subschemeι :=
    Stacks.Divisors.zeroScheme_pullback D.subschemeι H (systemSection s b)
  have openC : C.comap j = F := by
    calc
      _ = (I b).comap (j ≫ D.subschemeι) := by rw [pull,Scheme.IdealSheafData.comap_comp]
      _ = (I b).comap (E.subschemeι ≫ U.ι) := by rw [tr]
      _ = (hyperplaneSection g b).comap E.subschemeι := by
        rw [Scheme.IdealSheafData.comap_comp,present b]
      _ = F := (Scheme.IdealSheafData.comap_comp _ _ _).symm
  have nw : w ≠ 0 := by
    intro he
    apply properC
    change F = ⊥
    rw [← openC]
    change (zeroScheme D.subscheme G w).comap j = ⊥
    rw [he,AlgebraicGeometry.zeroScheme_zero,Scheme.IdealSheafData.comap_bot]
  have hC : Stacks.Divisors.IsEffectiveCartierDivisor C :=
    isEffectiveCartierDivisor_zeroScheme_of_ne_zero G w nw
  obtain ⟨j', j'Open, tr', jr'⟩ := cutOpenMap j C F openC
  letI : IsOpenImmersion j' := j'Open
  letI : IsIntegral F.subscheme := intCU
  letI : IsIntegral j'.opensRange.toScheme := IsIntegral.of_isIso j'.isoOpensRange.hom
  have intact := projected_regularPair_integral_of_integral_open p dimX D hD C hC j'.opensRange
    (cutClosedOutside jr' outside)
  refine ⟨a,b,nz,inferInstanceAs (IsIntegral D.subscheme),hD,nw,intact,hC,j' w₀,
    E.subschemeι (F.subschemeι w₀),hit,?_⟩
  exact (congrArg (fun f : E.subscheme ⟶ X => f (F.subschemeι w₀)) tr).symm.trans
    (congrArg D.subschemeι (congrArg (fun f : F.subscheme ⟶ D.subscheme => f w₀) tr').symm)

end FanoThreefolds.PanelE
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections (globalSectionsModule baseRingHom)
open Stacks.AlgebraicGeometry.GeneratingSectionsRestrict (pullbackSectionsₗ)
open MMP.Threefold.Bridges

universe u

namespace FanoThreefolds.PanelE

attribute [local instance] globalSectionsModule recognitionDivisorInvertible MvPolynomial.gradedAlgebra

/-- The usual coordinate identity of the morphism of a generated tuple implies
the simultaneous scheme-theoretic hyperplane comparison for *all* coefficients. -/
theorem projected_cut_presentation_of_coordinates
    {k : Type u} [Field k] {X V : Scheme.{u}}
    [X.Over (Spec (.of k))] [V.Over (Spec (.of k))]
    (i : V ⟶ X) (hi : i ≫ X ↘ Spec (.of k) = V ↘ Spec (.of k))
    (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H] {n : ℕ}
    (s : Fin (n+1) → Γ(H,⊤))
    (g : V ⟶ AlgebraicGeometry.Proj (polyGrading k n))
    (triangle : g ≫ Stacks.ProjectiveCohomology.projModelToSpec k n = V ↘ Spec (.of k))
    (e : pullTwist g ≅ (Scheme.Modules.pullback i).obj H)
    (coordinates : ∀ j, e.hom.app ⊤ (pulledSystem g j) = pullbackGlobalSections i H (s j))
    (a : Fin (n+1) → k) :
    (zeroScheme X H (systemSection s a)).comap i = hyperplaneSection g a := by
  classical
  let G := (Scheme.Modules.pullback i).obj H
  letI : Stacks.Ample.IsInvertibleModule V G := isInvertible_pullbackObj i H
  let r := pullbackSectionsₗ k i H hi
  let l : Γ(pullTwist g,⊤) →ₗ[k] Γ(G,⊤) := {
    toFun := fun v => e.hom.app ⊤ v
    map_add' := fun v w => (e.hom.app ⊤).hom.map_add v w
    map_smul' := fun z v => Scheme.Modules.Hom.app_smul e.hom (baseRingHom k V z) v }
  have agree : e.hom.app ⊤ (systemSection (pulledSystem g) a) =
      pullbackGlobalSections i H (systemSection s a) := by
    change l (systemSection (pulledSystem g) a) = r (systemSection s a)
    simp only [systemSection_apply,map_sum,map_smul]
    exact Finset.sum_congr rfl fun j _ => congrArg (a j • ·) (coordinates j)
  calc
    _ = zeroScheme V G (pullbackGlobalSections i H (systemSection s a)) :=
      (Stacks.Divisors.zeroScheme_pullback i H _).symm
    _ = zeroScheme V G (e.hom.app ⊤ (systemSection (pulledSystem g) a)) :=
      congrArg (zeroScheme V G) agree.symm
    _ = zeroScheme V (pullTwist g) (systemSection (pulledSystem g) a) :=
      Stacks.Divisors.zeroScheme_congr_iso e _
    _ = _ := zeroScheme_pulledSystem triangle a

/-- Every linear combination of the through-fibre coordinates vanishes on
the *entire scheme fibre* if the coordinates vanish on it, including its
nilpotent directions. -/
theorem projected_sections_vanish_on_subscheme
    {k : Type u} [Field k] {X T : Scheme.{u}}
    [X.Over (Spec (.of k))] [T.Over (Spec (.of k))]
    (i : T ⟶ X) (hi : i ≫ X ↘ Spec (.of k) = T ↘ Spec (.of k))
    (H : X.Modules) {n : ℕ} (s : Fin (n+1) → Γ(H,⊤))
    (vanishes : ∀ j, pullbackGlobalSections i H (s j) = 0) (a : Fin (n+1) → k) :
    pullbackGlobalSections i H (systemSection s a) = 0 := by
  classical
  let r := pullbackSectionsₗ k i H hi
  change r (systemSection s a) = 0
  rw [systemSection_apply, map_sum]
  exact Finset.sum_eq_zero fun j _ => by
    rw [map_smul, show r (s j) = 0 from vanishes j, smul_zero]

/-- The common scheme on which the coordinates vanish factors through the actual
two successive zero schemes. This works for a nonreduced test or fibre. -/
theorem projected_pair_contains_subscheme
    {k : Type u} [Field k] {X T : Scheme.{u}}
    [X.Over (Spec (.of k))] [T.Over (Spec (.of k))]
    (i : T ⟶ X) (hi : i ≫ X ↘ Spec (.of k) = T ↘ Spec (.of k))
    (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    {n : ℕ} (s : Fin (n+1) → Γ(H,⊤))
    (vanishes : ∀ j, pullbackGlobalSections i H (s j) = 0)
    (a b : Fin (n+1) → k) :
    let D := zeroScheme X H (systemSection s a)
    let G := (Scheme.Modules.pullback D.subschemeι).obj H
    letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj _ _
    let C := zeroScheme D.subscheme G (pullbackGlobalSections D.subschemeι H (systemSection s b))
    ∃ z : T ⟶ C.subscheme, z ≫ C.subschemeι ≫ D.subschemeι = i := by
  let D := zeroScheme X H (systemSection s a)
  let E := zeroScheme X H (systemSection s b)
  let G := (Scheme.Modules.pullback D.subschemeι).obj H
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj _ _
  let C := zeroScheme D.subscheme G (pullbackGlobalSections D.subschemeι H (systemSection s b))
  have pull : C = E.comap D.subschemeι :=
    Stacks.Divisors.zeroScheme_pullback D.subschemeι H (systemSection s b)
  let factors (J : D.subscheme.IdealSheafData) : Prop :=
    ∃ z : T ⟶ J.subscheme, z ≫ J.subschemeι ≫ D.subschemeι = i
  change factors C
  apply Eq.mpr (congrArg factors pull)
  obtain ⟨f,hf⟩ := (pullbackSection_eq_zero_iff_factorsThrough_zeroScheme X H
    (systemSection s a) i).1 (projected_sections_vanish_on_subscheme i hi H s vanishes a)
  obtain ⟨g,hg⟩ := (pullbackSection_eq_zero_iff_factorsThrough_zeroScheme X H
    (systemSection s b) i).1 (projected_sections_vanish_on_subscheme i hi H s vanishes b)
  let u := pullback.lift (f : T ⟶ D.subscheme) (g : T ⟶ E.subscheme) (hf.trans hg.symm)
  refine ⟨u ≫ (E.comapIso D.subschemeι).inv, ?_⟩
  have fst : u ≫ pullback.fst D.subschemeι E.subschemeι = f :=
    pullback.lift_fst f g (hf.trans hg.symm)
  have bridge : (u ≫ (E.comapIso D.subschemeι).inv) ≫ (E.comap D.subschemeι).subschemeι = f :=
    (Category.assoc _ _ _).trans
      ((congrArg (fun z => u ≫ z) (E.comapIso_inv_subschemeι D.subschemeι)).trans fst)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun z : T ⟶ D.subscheme => z ≫ D.subschemeι) bridge).trans hf)

/-- Two successive effective Cartier divisors on a pure threefold give the
actual dimension-one scheme used by the separation theorem. -/
theorem projected_pair_dimension_one {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] (dimX : RelativeDimension p 3)
    (D : X.IdealSheafData) (hD : Stacks.Divisors.IsEffectiveCartierDivisor D)
    (C : D.subscheme.IdealSheafData) (hC : Stacks.Divisors.IsEffectiveCartierDivisor C)
    [Nonempty C.subscheme] : topologicalKrullDim C.subscheme = 1 := by
  have cutFiniteType {Y : Scheme.{u}} (I : Y.IdealSheafData) : LocallyOfFiniteType I.subschemeι :=
    ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType I.subschemeι).1
      ((IsClosedImmersion.iff_isFinite_and_mono I.subschemeι).1
        (IsClosedImmersion.instSubschemeι I)).1).2
  letI : LocallyOfFiniteType D.subschemeι := cutFiniteType D
  letI : LocallyOfFiniteType C.subschemeι := cutFiniteType C
  let q := D.subschemeι ≫ p
  letI : LocallyOfFiniteType q := locallyOfFiniteType_comp D.subschemeι p
  letI : LocallyOfFiniteType (C.subschemeι ≫ q) := locallyOfFiniteType_comp C.subschemeι q
  have hq : RelativeDimension q 2 := relativeDimension_of_isRelativeEffectiveCartierDivisor
    p 2 dimX D ⟨hD,flat_of_isField_stalk _ (fun x => isField_stalk_Spec_field k (q x))⟩
  have hc := relativeDimension_of_isRelativeEffectiveCartierDivisor q 1 hq C
    ⟨hC,flat_of_isField_stalk _ (fun x => isField_stalk_Spec_field k ((C.subschemeι ≫ q) x))⟩
  exact topologicalKrullDim_eq_of_relativeDimension (C.subschemeι ≫ q) hc

end FanoThreefolds.PanelE
end

section
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj (degreeSection twistingSheaf)
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff polyGrading)
open Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections
open Stacks.NonvanishingOpen (nonvanishingOpen)
open MMP.Threefold.Bridges

universe u

namespace FanoThreefolds.PanelE

attribute [local instance] globalSectionsModule recognitionDivisorInvertible MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {U : Scheme.{u}} [U.Over (Spec (.of k))]
  {A : Type u} [AddCommGroup A] [Module k A] {n : ℕ} (b : Module.Basis (Fin (n+1)) k A)
  (G : U.Modules) [Stacks.Ample.IsInvertibleModule U G] (v : A →ₗ[k] Γ(G,⊤))
  (free : ⨆ w : A, nonvanishingOpen U G (v w) = ⊤)

/-- The map of the chosen free linear system in the literal polynomial
projective model over its original field. -/
noncomputable def projectedGeneratedMap : U ⟶ AlgebraicGeometry.Proj (polyGrading k n) :=
  morphismOfGeneratingSections k A G v free ≫ (projectiveSpaceOfModuleIsoProjMvPolynomial b).hom

theorem projectedGeneratedMap_over :
    projectedGeneratedMap b G v free ≫ Stacks.ProjectiveCohomology.projModelToSpec k n =
      U ↘ Spec (.of k) := by
  rw [← Stacks.ProjectiveCohomology.projToSpecCoeff_eq_projModelToSpec,
    projectedGeneratedMap,Category.assoc,projToSpecCoeff,
    Stacks.ProjBaseChange.projZeroRingHom'_comp_algebraMap,
    projectiveSpaceOfModuleIsoProjMvPolynomial_hom_comp_toSpecZero]
  exact Stacks.AlgebraicGeometry.ProjectiveSpaceCoordinateSquare.morphismOfGeneratingSections_comp_projectiveSpaceOfModuleToSpec
    v free

/-- Passing to polynomial coordinates preserves the dimension of the
projectivized subsystem's actual image. -/
theorem projectedGeneratedMap_imageDimension :
    topologicalKrullDim (closure (Set.range (projectedGeneratedMap b G v free))) =
      topologicalKrullDim (closure (Set.range (morphismOfGeneratingSections k A G v free))) := by
  let f := morphismOfGeneratingSections k A G v free
  let m := (projectiveSpaceOfModuleIsoProjMvPolynomial b).hom
  change topologicalKrullDim (closure (Set.range ((m : _ → _) ∘ (f : _ → _)))) = _
  have move (S : Set (projectiveSpaceOfModule k A)) : closure (m '' S) = m '' closure S :=
    (m.homeomorph.image_closure S).symm
  rw [Set.range_comp, move]
  exact topologicalKrullDim_image_of_isEmbedding m.homeomorph.isEmbedding _

private theorem projectedPullUnit {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules) (z : Γ(M,⊤)) :
    pullbackGlobalSections f M z = Stacks.AlgebraicGeometry.PullbackUnit.pullbackSection f M z :=
  Stacks.NonvanishingPullback.pullbackGlobalSections_eq_pullbackGlobalSection f M z

set_option maxHeartbeats 700000 in
/-- With the actual graded basis map giving the polarization, pullback of the
`i`th homogeneous coordinate is the chosen `i`th section, including its
scheme-theoretic zero ideal. -/
theorem projectedGeneratedMap_coordinates :
    ∃ e : pullTwist (projectedGeneratedMap b G v free) ≅ G,
      ∀ i, e.hom.app ⊤ (pulledSystem (projectedGeneratedMap b G v free) i) = v (b i) := by
  let f := morphismOfGeneratingSections k A G v free
  let m := (projectiveSpaceOfModuleIsoProjMvPolynomial b).hom
  let P := AlgebraicGeometry.Proj (polyGrading k n)
  let L : P.Modules := twistingSheaf (polyGrading k n) 1
  let N := twistingSheaf (grading k A) 1
  let hrel := irrelevant_le_map_gradedMvPolynomialInv b
  have onto : Function.Surjective (SymPow.gradedMvPolynomialInv b :
      MvPolynomial (Fin (n+1)) k → SymmetricAlgebra k A) :=
    (SymmetricAlgebra.equivMvPolynomial b).symm.surjective
  let gen := MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin (n+1)) k
  let q : (Scheme.Modules.pullback m).obj L ≅ N :=
    Stacks.AlgebraicGeometry.ProjMapTwistDegreeSection.pullbackTwistIso
      (SymPow.gradedMvPolynomialInv b) hrel onto gen 1
  let t := twistIsoOfGeneratingSections k A G v free
  let c := ((Scheme.Modules.pullbackComp f m).app L).symm
  refine ⟨c ≪≫ (Scheme.Modules.pullback f).mapIso q ≪≫ t, ?_⟩
  intro i
  let a : polyGrading k n 1 := ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X k i⟩
  let sectionP := degreeSection (polyGrading k n) 1 a
  let vec := degreeOneElement k A (b i)
  have xi : (⟨SymPow.gradedMvPolynomialInv b a,(SymPow.gradedMvPolynomialInv b).map_mem a.2⟩ :
      grading k A 1) = vec := by
    apply Subtype.ext
    have h : (SymmetricAlgebra.equivMvPolynomial b) (SymmetricAlgebra.ι k A (b i)) =
        MvPolynomial.X i := by
      rw [Stacks.SymmetricFree.equivMvPolynomial_ι,Module.Basis.constr_basis]
    change SymPow.gradedMvPolynomialInv b (MvPolynomial.X i) = SymmetricAlgebra.ι k A (b i)
    rw [SymPow.gradedMvPolynomialInv_apply,← h,AlgEquiv.symm_apply_apply]
  have qm : q.hom.app ⊤ (pullbackGlobalSections m L sectionP) = degreeSection (grading k A) 1 vec := by
    rw [projectedPullUnit]
    exact (Stacks.AlgebraicGeometry.ProjMapTwistDegreeSection.pullbackTwistIso_degreeSection
      (SymPow.gradedMvPolynomialInv b) hrel onto gen 1 a).trans
        (congrArg (degreeSection (grading k A) 1) xi)
  have co : c.hom.app ⊤ (pulledSystem (projectedGeneratedMap b G v free) i) =
      pullbackGlobalSections f _ (pullbackGlobalSections m L sectionP) := by
    change c.hom.app ⊤ (pullbackGlobalSections (f ≫ m) L sectionP) = _
    simp only [projectedPullUnit]
    exact Stacks.AlgebraicGeometry.PullbackUnit.pullbackComp_inv_pullbackSection f m L sectionP
  have natural := (Stacks.AlgebraicGeometry.IdealOfClosedSubscheme.pullbackGlobalSections_naturality
    f q.hom (pullbackGlobalSections m L sectionP)).symm
  change t.hom.app ⊤ (((Scheme.Modules.pullback f).map q.hom).app ⊤
    (c.hom.app ⊤ (pulledSystem (projectedGeneratedMap b G v free) i))) = _
  rw [co,natural,qm]
  exact twistIso_pullbackSectionOne k A G v free (b i)

/-- For a tuple one may use the standard basis and its finite linear
combination map. No coordinate-polarization comparison is an input. -/
theorem projectedGeneratedTuple_coordinates {k : Type u} [Field k] {U : Scheme.{u}}
    [U.Over (Spec (.of k))] (G : U.Modules) [Stacks.Ample.IsInvertibleModule U G]
    {n : ℕ} (s : Fin (n+1) → Γ(G,⊤))
    (free : ⨆ a : Fin (n+1) → k, nonvanishingOpen U G (systemSection s a) = ⊤) :
    let j := projectedGeneratedMap (Pi.basisFun k (Fin (n+1))) G (systemSection s) free
    ∃ e : pullTwist j ≅ G, ∀ i, e.hom.app ⊤ (pulledSystem j i) = s i := by
  classical
  obtain ⟨e,he⟩ := projectedGeneratedMap_coordinates (Pi.basisFun k (Fin (n+1))) G
    (systemSection s) free
  exact ⟨e,fun i => (he i).trans (by
    simp [Pi.basisFun_apply,systemSection,Fintype.linearCombination_apply_single])⟩

set_option maxHeartbeats 800000 in
/-- For a finite-base subsystem with three-dimensional rational image, two
sections cut an actual integral curve on the original smooth threefold,
through the whole supplied test scheme and meeting an arbitrary nonempty
open of the free locus. Both Cartier properties follow from the choices. -/
theorem exists_integral_original_pair_through_test
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Z : Scheme.{u}}
    [X.Over (Spec (.of k))] [Z.Over (Spec (.of k))]
    [IsVariety k (X ↘ Spec (.of k))] [Smooth (X ↘ Spec (.of k))]
    (dimX : RelativeDimension (X ↘ Spec (.of k)) 3)
    (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H] {n : ℕ}
    (s : Fin (n+1) → Γ(H,⊤)) (U : X.Opens)
    (closed : ∀ x : X, x ∉ U → IsClosed ({x} : Set X))
    (r : Z ⟶ X) (overZ : r ≫ X ↘ Spec (.of k) = Z ↘ Spec (.of k))
    (through : ∀ i, pullbackGlobalSections r H (s i) = 0) :
    letI : U.toScheme.Over (Spec (.of k)) := ⟨U.ι ≫ X ↘ Spec (.of k)⟩
    let G := (Scheme.Modules.pullback U.ι).obj H
    letI : Stacks.Ample.IsInvertibleModule U.toScheme G := isInvertible_pullbackObj _ _
    let b : Fin (n+1) → Γ(G,⊤) := fun i => pullbackGlobalSections U.ι H (s i)
    ∀ (free : ⨆ a : Fin (n+1) → k, nonvanishingOpen U.toScheme G (systemSection b a) = ⊤),
      topologicalKrullDim (closure (Set.range (morphismOfGeneratingSections k (Fin (n+1) → k)
        G (systemSection b) free))) = 3 →
      ∀ (V : U.toScheme.Opens), (V : Set U.toScheme).Nonempty →
      ∃ a c : Fin (n+1) → k,
        let t := systemSection s a
        let D := zeroScheme X H t
        let M := (Scheme.Modules.pullback D.subschemeι).obj H
        letI : Stacks.Ample.IsInvertibleModule D.subscheme M := isInvertible_pullbackObj _ _
        let z := pullbackGlobalSections D.subschemeι H (systemSection s c)
        let C := zeroScheme D.subscheme M z
        t ≠ 0 ∧ z ≠ 0 ∧ IsIntegral D.subscheme ∧ IsIntegral C.subscheme ∧
          Stacks.Divisors.IsEffectiveCartierDivisor D ∧ Stacks.Divisors.IsEffectiveCartierDivisor C ∧
          topologicalKrullDim C.subscheme = 1 ∧
          (∃ w : Z ⟶ C.subscheme, w ≫ C.subschemeι ≫ D.subschemeι = r) ∧
          ∃ x : C.subscheme, D.subschemeι (C.subschemeι x) ∈ U.ι '' (V : Set U.toScheme) := by
  classical
  letI : U.toScheme.Over (Spec (.of k)) := ⟨U.ι ≫ X ↘ Spec (.of k)⟩
  let G := (Scheme.Modules.pullback U.ι).obj H
  letI : Stacks.Ample.IsInvertibleModule U.toScheme G := isInvertible_pullbackObj _ _
  let b : Fin (n+1) → Γ(G,⊤) := fun i => pullbackGlobalSections U.ι H (s i)
  dsimp only
  intro free dim V nonempty
  let basis := Pi.basisFun k (Fin (n+1))
  let g := projectedGeneratedMap basis G (systemSection b) free
  have tri := projectedGeneratedMap_over basis G (systemSection b) free
  obtain ⟨e,he⟩ := projectedGeneratedTuple_coordinates G b free
  have presentation := projected_cut_presentation_of_coordinates U.ι rfl H s g tri e he
  have dimG := (projectedGeneratedMap_imageDimension basis G (systemSection b) free).trans dim
  obtain ⟨a,c,nt,integralD,cartierD,nz,integralC,cartierC,hit⟩ :=
    exists_original_integral_projected_pair dimX H s U closed g tri presentation dimG V nonempty
  letI := integralC
  exact ⟨a,c,nt,nz,integralD,integralC,cartierD,cartierC,
    projected_pair_dimension_one (X ↘ Spec (.of k)) dimX _ cartierD _ cartierC,
    projected_pair_contains_subscheme r overZ H s through a c,hit⟩

end FanoThreefolds.PanelE
end

section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.NonvanishingOpen (nonvanishingOpen)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections (globalSectionsModule)
open MMP.Threefold.Bridges

universe u

namespace FanoThreefolds.PanelE

attribute [local instance] globalSectionsModule MvPolynomial.gradedAlgebra recognitionDivisorInvertible

/-- On the original polarized source, the through-point hyperplanes give a
subsystem free away from the fibre and vanishing on the whole scheme fibre.
Their coefficient vectors span the full marked hyperplane space. -/
theorem exists_polarized_subsystem_through_finite_fiber
    {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {n : ℕ} (f : X ⟶ AlgebraicGeometry.Proj (polyGrading k n)) [IsFinite f]
    (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H] (pol : pullTwist f ≅ H)
    (y : AlgebraicGeometry.Proj (polyGrading k n)) (hy : IsClosed ({y} : Set _)) :
    let U : X.Opens := f ⁻¹ᵁ ⟨({y} : Set _)ᶜ,hy.isOpen_compl⟩
    letI : U.toScheme.Over (Spec (.of k)) := ⟨U.ι ≫ X ↘ Spec (.of k)⟩
    let G := (Scheme.Modules.pullback U.ι).obj H
    letI : Stacks.Ample.IsInvertibleModule U.toScheme G := isInvertible_pullbackObj _ _
    (∀ x : X, x ∉ U → IsClosed ({x} : Set X)) ∧
      ∃ h : Fin (n+1) → (Fin (n+1) → k),
        let s : Fin (n+1) → Γ(H,⊤) := fun i => pol.hom.app ⊤
          (pullbackGlobalSections f (twistOne k n) (formSection (linearForm (h i))))
        let v : Fin (n+1) → Γ(G,⊤) := fun i => pullbackGlobalSections U.ι H (s i)
        (∀ a, a ∈ Submodule.span k (Set.range h) ↔
          (linearForm a : MvPolynomial (Fin (n+1)) k) ∈ y.asHomogeneousIdeal) ∧
        (⨆ a : Fin (n+1) → k, nonvanishingOpen U.toScheme G (systemSection v a)) = ⊤ ∧
        (∀ i, pullbackGlobalSections (f.fiberι y) H (s i) = 0) ∧
        ∀ {T : Scheme.{u}} (j : T ⟶ X) (a : T ⟶ Spec ((AlgebraicGeometry.Proj
            (polyGrading k n)).residueField y)),
          j ≫ f = a ≫ (AlgebraicGeometry.Proj (polyGrading k n)).fromSpecResidueField y →
          ∀ i, pullbackGlobalSections j H (s i) = 0 := by
  classical
  let U : X.Opens := f ⁻¹ᵁ ⟨({y} : Set _)ᶜ,hy.isOpen_compl⟩
  letI : U.toScheme.Over (Spec (.of k)) := ⟨U.ι ≫ X ↘ Spec (.of k)⟩
  let G := (Scheme.Modules.pullback U.ι).obj H
  letI : Stacks.Ample.IsInvertibleModule U.toScheme G := isInvertible_pullbackObj _ _
  let L := twistOne k n
  let M := pullTwist f
  letI : Stacks.Ample.IsInvertibleModule X M := isInvertible_pullbackObj _ _
  refine ⟨fun x hx => projected_point_closed_in_finite_fiber f y hy x (by
    change ¬ f x ≠ y at hx
    exact not_not.mp hx),?_⟩
  obtain ⟨h,span,away,vanishes⟩ := exists_projected_coordinates_of_map f y hy
  let b := fun i => pullbackGlobalSections f L (formSection (linearForm (h i)))
  let s : Fin (n+1) → Γ(H,⊤) := fun i => pol.hom.app ⊤ (b i)
  let v : Fin (n+1) → Γ(G,⊤) := fun i => pullbackGlobalSections U.ι H (s i)
  have zero {T : Scheme.{u}} (j : T ⟶ X)
      (a : T ⟶ Spec ((AlgebraicGeometry.Proj (polyGrading k n)).residueField y))
      (tr : j ≫ f = a ≫ (AlgebraicGeometry.Proj (polyGrading k n)).fromSpecResidueField y)
      (i : Fin (n+1)) : pullbackGlobalSections j H (s i) = 0 := by
    change pullbackGlobalSections j H (pol.hom.app ⊤ (b i)) = _
    rw [Stacks.AlgebraicGeometry.IdealOfClosedSubscheme.pullbackGlobalSections_naturality,
      show pullbackGlobalSections j M (b i) = 0 from vanishes j a tr i, map_zero]
  refine ⟨h,span,?_,zero (f.fiberι y) (f.fiberToSpecResidueField y) (f.fiber_fac y),@zero⟩
  apply eq_top_iff.mpr
  intro x _
  have nx : f (U.ι x) ≠ y := x.2
  obtain ⟨i,hi⟩ := (away (U.ι x)).2 nx
  apply Opens.mem_iSup.mpr
  refine ⟨Pi.single i (1 : k),?_⟩
  have evaluate : systemSection v (Pi.single i (1 : k)) = v i := by
    simp [systemSection,Fintype.linearCombination_apply_single]
  rw [evaluate]
  change x ∈ nonvanishingOpen U.toScheme G (pullbackGlobalSections U.ι H (s i))
  rw [Stacks.AlgebraicGeometry.GeneratingSectionsRestrict.nonvanishingOpen_pullbackGlobalSections]
  change U.ι x ∈ Stacks.Ample.nonvanishingLocus H (pol.hom.app ⊤ (b i))
  rw [Stacks.Ample.nonvanishingLocus_congr]
  exact hi

end FanoThreefolds.PanelE
end

section
open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections
open MMP.Threefold.Bridges
open Stacks.NonvanishingOpen (nonvanishingOpen)

universe u

namespace FanoThreefolds.PanelE

attribute [local instance] globalSectionsModule recognitionDivisorInvertible MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 700000 in
/-- If an original anticanonical subsystem generates off a closed-point set
and has three-dimensional image there, the complete original system generates at
every point, including the entire omitted set. No integral curve is supplied. -/
theorem anticanonicalGeneration_of_threeDimensional_free_locus
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsProjectiveVariety k (X ↘ Spec (.of k))]
    [Smooth (X ↘ Spec (.of k))] (dim : topologicalKrullDim X = 3)
    (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (anti : H ≅ sheafDual (canonicalBundle (X ↘ Spec (.of k)))) (amp : Scheme.Modules.IsAmple X H)
    {n : ℕ} (s : Fin (n+1) → Γ(H,⊤)) (U : X.Opens)
    (closed : ∀ x : X, x ∉ U → IsClosed ({x} : Set X)) :
    letI : U.toScheme.Over (Spec (.of k)) := ⟨U.ι ≫ X ↘ Spec (.of k)⟩
    let G := (Scheme.Modules.pullback U.ι).obj H
    letI : Stacks.Ample.IsInvertibleModule U.toScheme G := isInvertible_pullbackObj _ _
    let b : Fin (n+1) → Γ(G,⊤) := fun i => pullbackGlobalSections U.ι H (s i)
    ∀ (free : ⨆ a : Fin (n+1) → k, nonvanishingOpen U.toScheme G (systemSection b a) = ⊤),
      topologicalKrullDim (closure (Set.range (morphismOfGeneratingSections k (Fin (n+1) → k)
        G (systemSection b) free))) = 3 →
      Stacks.ProjectiveFromSections.GeneratesStalks (id : Γ(H,⊤) → Γ(H,⊤)) := by
  classical
  let p := X ↘ Spec (.of k)
  letI : IsIntegral X := (inferInstance : IsProjectiveVariety k p).toIsVariety.toIsIntegral
  letI : U.toScheme.Over (Spec (.of k)) := ⟨U.ι ≫ p⟩
  let G := (Scheme.Modules.pullback U.ι).obj H
  letI : Stacks.Ample.IsInvertibleModule U.toScheme G := isInvertible_pullbackObj _ _
  let b : Fin (n+1) → Γ(G,⊤) := fun i => pullbackGlobalSections U.ι H (s i)
  dsimp only
  intro free imageDim
  have rel : RelativeDimension p 3 :=
    (relativeDimension_iff_forall_topologicalKrullDimAt p 3).2 fun x =>
      (topologicalKrullDimAt_eq_fiber_of_subsingleton p x).symm.trans
        ((topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X p x).symm.trans dim)
  let B := Pi.basisFun k (Fin (n+1))
  let g := projectedGeneratedMap B G (systemSection b) free
  have triangle := projectedGeneratedMap_over B G (systemSection b) free
  have gd : topologicalKrullDim (closure (Set.range g)) = 3 :=
    (projectedGeneratedMap_imageDimension B G (systemSection b) free).trans imageDim
  have ne : ((⊤ : U.toScheme.Opens) : Set U.toScheme).Nonempty := by
    by_contra empty
    letI : IsEmpty U.toScheme := ⟨fun z => empty ⟨z,trivial⟩⟩
    rw [Set.range_eq_empty (⇑g), closure_empty] at gd
    let P := AlgebraicGeometry.Proj (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading k n)
    have bot := (topologicalKrullDim_eq_bot_iff_isEmpty (↥(∅ : Set P))).mpr inferInstance
    exact (by decide : (⊥ : WithBot ℕ∞) ≠ 3) (bot.symm.trans gd)
  obtain ⟨e,he⟩ := projectedGeneratedTuple_coordinates G b free
  have eqn := projected_cut_presentation_of_coordinates U.ι rfl H s g triangle e he
  obtain ⟨a,c,_,hD,cart,_,hC,cartC,_⟩ :=
    exists_original_integral_projected_pair rel H s U closed g triangle eqn gd ⊤ ne
  let t := systemSection s a
  let D := zeroScheme X H t
  let M := (Scheme.Modules.pullback D.subschemeι).obj H
  letI : Stacks.Ample.IsInvertibleModule D.subscheme M := isInvertible_pullbackObj _ _
  let z := pullbackGlobalSections D.subschemeι H (systemSection s c)
  let C := zeroScheme D.subscheme M z
  letI : IsIntegral C.subscheme := hC
  have dc := projected_pair_dimension_one p rel D cart C cartC
  let v := Stacks.SheafOfModules.sectionsOfTop H t
  have vt : v.eval (op ⊤) = t := Stacks.SheafOfModules.sectionsOfTop_eval_top H t
  have vr : IsRegularSection X.sheaf.obj X.ringCatSheaf.property v :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X H v).mp
      (by rw [vt]; exact cart)
  have usePair := anticanonicalGeneration_of_integralSectionCurve p dim H anti amp v vr
  dsimp only at usePair
  rw [vt] at usePair
  let w := Stacks.SheafOfModules.sectionsOfTop M z
  have wz : w.eval (op ⊤) = z := Stacks.SheafOfModules.sectionsOfTop_eval_top M z
  have wr : IsRegularSection _ _ w := (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection
    D.subscheme M w).mp (by rw [wz]; exact cartC)
  exact usePair w wr (by rw [wz]; exact dc) (by rw [wz]; exact hC)

end FanoThreefolds.PanelE
end

section
open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.NonvanishingOpen (nonvanishingOpen)
open MMP.Threefold.Bridges

universe u
namespace FanoThreefolds.PanelE

attribute [local instance] globalSectionsModule MvPolynomial.gradedAlgebra recognitionDivisorInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1000000 in
/-- Original anticanonical sections separate a given length-two subscheme when
an actual subsystem through it is free off closed points and projects its free
open to dimension three. The integral pair through the test is constructed.
The original polarized finite map must be an isomorphism on an open met by
the free locus. The length-two test itself can be nonreduced. -/
theorem anticanonical_separates_of_projected_dimension
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y Z : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsProjectiveVariety k (X ↘ Spec (.of k))]
    [Smooth (X ↘ Spec (.of k))] (dX : topologicalKrullDim X = 3)
    (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (anti : H ≅ sheafDual (canonicalBundle (X ↘ Spec (.of k)))) (amp : Scheme.Modules.IsAmple X H)
    (f : X ⟶ Y) [IsFinite f] {m : ℕ} (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k m))
    [IsClosedImmersion i] (o : Y.Opens) (iso : IsIso (f ∣_ o))
    (tr : (f ≫ i) ≫ projToSpecCoeff k m = X ↘ Spec (.of k))
    (pol : (Scheme.Modules.pullback (f ≫ i)).obj (twistingSheaf (polyGrading k m) 1) ≅ H)
    (r : Z ⟶ X) [hr : IsClosedImmersion r] (length : IsZeroDimensionalOfDegree (r ≫ X ↘ Spec (.of k)) 2)
    {n : ℕ} (s : Fin (n+1) → Γ(H,⊤)) (van : ∀ a, pullbackGlobalSections r H (s a) = 0)
    (U : X.Opens) (closed : ∀ x : X, x ∉ U → IsClosed ({x} : Set X))
    (meets : ∃ x : U.toScheme, f (U.ι x) ∈ o) :
    letI : U.toScheme.Over (Spec (.of k)) := ⟨U.ι ≫ X ↘ Spec (.of k)⟩
    let G := (Scheme.Modules.pullback U.ι).obj H
    letI : Stacks.Ample.IsInvertibleModule U.toScheme G := isInvertible_pullbackObj _ _
    let b := fun a => pullbackGlobalSections U.ι H (s a)
    ∀ (free : ⨆ a : Fin (n+1) → k, nonvanishingOpen U.toScheme G (systemSection b a) = ⊤),
      topologicalKrullDim (closure (Set.range (morphismOfGeneratingSections k (Fin (n+1) → k)
        G (systemSection b) free))) = 3 → Function.Surjective (pullbackSectionTop r H) := by
  classical
  let p := X ↘ Spec (.of k)
  letI : Z.Over (Spec (.of k)) := ⟨r ≫ p⟩
  letI : U.toScheme.Over (Spec (.of k)) := ⟨U.ι ≫ p⟩
  let G := (Scheme.Modules.pullback U.ι).obj H
  letI : Stacks.Ample.IsInvertibleModule U.toScheme G := isInvertible_pullbackObj _ _
  refine fun free image => ?_
  let V := U.ι ⁻¹ᵁ (f ⁻¹ᵁ o)
  have live : (V : Set U.toScheme).Nonempty := meets
  letI : IsIntegral X := (inferInstance : IsProjectiveVariety k p).toIsVariety.toIsIntegral
  have rel : RelativeDimension p 3 :=
    (relativeDimension_iff_forall_topologicalKrullDimAt p 3).2 fun x =>
      (topologicalKrullDimAt_eq_fiber_of_subsingleton p x).symm.trans
        ((topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X p x).symm.trans dX)
  obtain ⟨a,c,_,_,_,intC,cartD,cartC,dC,inside,hit⟩ :=
    exists_integral_original_pair_through_test rel H s U closed r rfl van free image V live
  let t := Stacks.SheafOfModules.sectionsOfTop H (systemSection s a)
  let D := zeroScheme X H (systemSection s a)
  let M := (Scheme.Modules.pullback D.subschemeι).obj H
  letI : Stacks.Ample.IsInvertibleModule D.subscheme M := isInvertible_pullbackObj _ _
  let z := Stacks.SheafOfModules.sectionsOfTop M (pullbackGlobalSections D.subschemeι H (systemSection s c))
  let C := zeroScheme D.subscheme M (pullbackGlobalSections D.subschemeι H (systemSection s c))
  have ht : t.eval (op ⊤) = systemSection s a := Stacks.SheafOfModules.sectionsOfTop_eval_top H _
  have hz : z.eval (op ⊤) = pullbackGlobalSections D.subschemeι H (systemSection s c) :=
    Stacks.SheafOfModules.sectionsOfTop_eval_top M _
  have rt : IsRegularSection _ _ t :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X H t).1 (by rw [ht]; exact cartD)
  have rz : IsRegularSection _ _ z :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection D.subscheme M z).1 (by rw [hz]; exact cartC)
  have lift := anticanonicalRegularPair_separates_test p dX H anti amp f o iso i tr pol t rt
  dsimp only at lift
  rw [ht] at lift
  have test := lift z rz
  try dsimp only at test
  rw [hz] at test
  have meetsC : ∃ w : C.subscheme, f ((C.subschemeι ≫ D.subschemeι) w) ∈ o := by
    obtain ⟨w,v,hv,eq⟩ := hit
    refine ⟨w,?_⟩
    change f (D.subschemeι (C.subschemeι w)) ∈ o
    rw [←eq]
    exact hv
  exact test dC intC meetsC r hr length inside

end FanoThreefolds.PanelE
end
