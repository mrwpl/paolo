import FanoThreefolds.NativeGenusBoundCanonicalPair
import FanoThreefolds.PanelEProjectedSystems
import MMP.AlgebraicGeometry.Intersection.CurveDegreeProjection

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.NonvanishingOpen (nonvanishingOpen)
open MMP.Threefold.Bridges

universe u
namespace FanoThreefolds.PanelE.GenusBound.Point

attribute [local instance] globalSectionsModule MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Over the isomorphism locus the ambient map embeds the cut curve.
A proper map from an integral curve meeting such an open is finite. -/
theorem finite_on_embedded_curve {k : Type u} [Field k] {Y C : Scheme.{u}}
    (s : Y ⟶ Spec (.of k)) [IsProper s] [IsIntegral C] (h : C ⟶ Y) [IsProper h]
    (dc : topologicalKrullDim C = 1) (U : Y.Opens) (emb : IsClosedImmersion (h ∣_ U))
    (meet : ∃ x : C, h x ∈ U) : IsFinite h := by
  have nc : ¬ ∃ y : Y, Set.range h = {y} := by
    rintro ⟨y,eq⟩
    obtain ⟨a,ha⟩ := meet
    have val : ∀ c : C, h c = y := Set.range_eq_singleton_iff.mp eq
    have mem (c : C) : c ∈ h ⁻¹ᵁ U := by
      change h c ∈ U
      rwa [val c,← val a]
    letI := emb
    letI : Subsingleton C := ⟨fun x z => by
      have e : (⟨x,mem x⟩ : h ⁻¹ᵁ U) = ⟨z,mem z⟩ :=
        (h ∣_ U).isClosedEmbedding.injective <| Subtype.ext <|
          (morphismRestrict_base_coe h U ⟨x,mem x⟩).trans
            ((val x).trans ((val z).symm.trans (morphismRestrict_base_coe h U ⟨z,mem z⟩).symm))
      exact congrArg Subtype.val e⟩
    have dz : topologicalKrullDim C = 0 := topologicalKrullDim_eq_zero_of_subsingleton
    exact (by decide : (0 : WithBot ℕ∞) ≠ 1) (dz.symm.trans dc)
  letI : IsProper (h ≫ s) := inferInstance
  letI : IsCurve k (h ≫ s) := (isCurve_iff k (h ≫ s)).2 ⟨{
    toIsIntegral := inferInstance
    toIsSeparated := IsProper.toIsSeparated (f := h ≫ s)
    toLocallyOfFiniteType := IsProper.toLocallyOfFiniteType (f := h ≫ s)
    toQuasiCompact := ⟨fun _ _ hU => (h ≫ s).isProperMap.isCompact_preimage hU⟩ },dc⟩
  letI : IsCurve k (h.imageι ≫ s) := MMP.Mori.isCurve_imageι_comp s h nc
  letI : IsProper (h.imageι ≫ s) := isProper_imageι_comp h s
  letI : IsFinite h.toImage := isFinite_of_not_constant k (h ≫ s) (h.imageι ≫ s) h.toImage
    (by rw [← Category.assoc,h.toImage_imageι]) (MMP.Mori.not_exists_toImage_eq h nc)
  exact h.toImage_imageι ▸ (inferInstance : IsFinite (h.toImage ≫ h.imageι))

private theorem composeTopSurj {X D C : Scheme.{u}} (j : C ⟶ D) (i : D ⟶ X)
    (H : X.Modules) (hi : Function.Surjective (pullbackSectionTop i H))
    (hj : Function.Surjective (pullbackSectionTop j ((Scheme.Modules.pullback i).obj H))) :
    Function.Surjective (pullbackSectionTop (j ≫ i) H) := by
  let e := (Scheme.Modules.pullbackComp j i).app H
  intro y
  obtain ⟨a, ha⟩ := hj (e.inv.val.app (op ⊤) y)
  obtain ⟨b, hb⟩ := hi a
  refine ⟨b, Scheme.Modules.inv_app_injective e (op ⊤) ?_⟩
  exact (pullbackSectionTop_comp j i H b).trans ((congrArg (pullbackSectionTop j _) hb).trans ha)

set_option maxHeartbeats 700000 in
private theorem separates_on_proper_cut {k : Type u} [Field k] [IsAlgClosed k]
    {C X Y : Scheme.{u}} (c : C ⟶ X) [IsClosedImmersion c] [IsIntegral C]
    (q : C ⟶ Spec (.of k)) [IsProper q] (dc : topologicalKrullDim C = 1)
    (f : X ⟶ Y) [IsProper f] (U : Y.Opens) (good : IsIso (f ∣_ U)) (meet : ∃ x : C, f (c x) ∈ U)
    {n : ℕ} (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k n)) [IsClosedImmersion i]
    (tri : (c ≫ f ≫ i) ≫ projToSpecCoeff k n = q)
    (H : X.Modules) (pol : (Scheme.Modules.pullback (f ≫ i)).obj (twistingSheaf (polyGrading k n) 1) ≅ H)
    (canonical : (Scheme.Modules.pullback c).obj H ≅ Stacks.Duality.dualizingSheafOverField q) :
    SurjectsOnDegreeTwo q ((Scheme.Modules.pullback c).obj H) := by
  classical
  letI : IsCurve k q := (isCurve_iff k q).2 ⟨{
    toIsIntegral := inferInstance
    toIsSeparated := IsProper.toIsSeparated (f := q)
    toLocallyOfFiniteType := IsProper.toLocallyOfFiniteType (f := q)
    toQuasiCompact := ⟨fun _ _ hU => q.isProperMap.isCompact_preimage hU⟩ }, dc⟩
  letI := fixedConstants_iso q (recognitionConstantRank q)
  let S : CohenMacaulayCurveSituation.{u} := { k := k, X := C, f := q, dimension_one := dc }
  let h := c ≫ f
  let a := h.toImage
  let m := h.imageι
  letI : IsProper h := inferInstanceAs (IsProper (c ≫ f))
  letI : IsIntegral h.image := Stacks.Chow.isIntegral_image h
  letI := good
  have emb : IsClosedImmersion (h ∣_ U) := by
    dsimp only [h]
    rw [morphismRestrict_comp]
    infer_instance
  letI : IsFinite h := finite_on_embedded_curve (i ≫ projToSpecCoeff k n) h dc U emb meet
  have fac : a ≫ m = c ≫ f := h.toImage_imageι
  letI : IsClosedImmersion m := inferInstanceAs (IsClosedImmersion h.ker.subschemeι)
  letI : IsFinite (a ≫ m) := fac.symm ▸ (inferInstanceAs (IsFinite h))
  letI : IsFinite a := IsFinite.of_comp a m
  letI : LocallyOfFiniteType a :=
    ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType a).mp (inferInstanceAs (IsFinite a))).2
  letI : IsDominant a := inferInstanceAs (IsDominant h.toImage)
  have deg : degreeOver a = 1 := degreeOne_toImage_of_closed_on_open h U emb meet
  have eqm : a ≫ (m ≫ i) = c ≫ (f ≫ i) := by
    rw [← Category.assoc, fac, Category.assoc]
  let T : (AlgebraicGeometry.Proj (polyGrading k n)).Modules := twistingSheaf (polyGrading k n) 1
  let cmp := (Scheme.Modules.pullbackCongr eqm).app T ≪≫
    ((Scheme.Modules.pullbackComp c (f ≫ i)).app T).symm ≪≫ (Scheme.Modules.pullback c).mapIso pol
  have triangle : (a ≫ (m ≫ i)) ≫ projToSpecCoeff k n = q :=
    (congrArg (· ≫ projToSpecCoeff k n) eqm).trans tri
  exact surjectsOnDegreeTwo_of_iso cmp
    (birationalCanonicalCurve_separates S a deg (m ≫ i) triangle (cmp ≪≫ canonical))

set_option maxHeartbeats 900000 in
/-- On an actual regular anticanonical pair with integral curve meeting the
isomorphism locus of the proper map to the threefold image, every contained
length-two subscheme imposes two independent conditions on the original
threefold sections. The test and the curve may be singular. -/
theorem proper_pair_separates_test {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X Y : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dx : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (anti : H ≅ sheafDual (canonicalBundle s)) {l : ℕ}
    (vol : selfIntersectionNumber k s (𝟙 X) 3 dx.le H = 2 * (l : ℤ))
    (rank : l + 3 ≤ Module.finrank k (globalSectionsOverField k s H))
    (f : X ⟶ Y) [IsProper f] (U : Y.Opens) (good : IsIso (f ∣_ U))
    {n : ℕ} (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k n)) [IsClosedImmersion i]
    (tri : (f ≫ i) ≫ projToSpecCoeff k n = s)
    (pol : (Scheme.Modules.pullback (f ≫ i)).obj (twistingSheaf (polyGrading k n) 1) ≅ H)
    (t : H.sections) (reg : IsRegularSection _ _ t) :
    let D := zeroScheme X H (t.eval (op ⊤))
    let b := D.subschemeι
    let G := (Scheme.Modules.pullback b).obj H
    letI := isInvertible_pullbackObj b H
    IsIntegral D.subscheme → ∀ (z : G.sections), IsRegularSection _ _ z →
      let C := zeroScheme D.subscheme G (z.eval (op ⊤))
      let c := C.subschemeι ≫ b
      topologicalKrullDim C.subscheme = 1 → IsIntegral C.subscheme →
      (∃ x : C.subscheme, f (c x) ∈ U) →
      ∀ {Z : Scheme.{u}} (r : Z ⟶ X), IsClosedImmersion r →
        IsZeroDimensionalOfDegree (r ≫ s) 2 →
        (∃ v : Z ⟶ C.subscheme, v ≫ c = r) → Function.Surjective (pullbackSectionTop r H) := by
  classical
  intro D b G
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj b H
  intro intD z hz C c dc integral meet Z r closed length factor
  letI : IsIntegral C.subscheme := integral
  let j := C.subschemeι
  let q := j ≫ b ≫ s
  letI : IsProper q := inferInstanceAs (IsProper (C.subschemeι ≫ D.subschemeι ≫ s))
  letI : IsClosedImmersion c := inferInstanceAs (IsClosedImmersion (C.subschemeι ≫ D.subschemeι))
  have cq : c ≫ s = q := Category.assoc j b s
  have cp : (c ≫ (f ≫ i)) ≫ projToSpecCoeff k n = q :=
    (Category.assoc c (f ≫ i) _).trans ((congrArg (c ≫ ·) tri).trans cq)
  obtain ⟨⟨ω⟩,lift,_⟩ := canonical_pair_restriction s dx H anti vol rank t reg intD z hz integral dc
  have sep := separates_on_proper_cut c q dc f U good meet i cp H pol ω
  obtain ⟨v, hv⟩ := factor
  letI : IsClosedImmersion (v ≫ c) := hv.symm ▸ closed
  have hvClosed := IsClosedImmersion.of_comp_isClosedImmersion v c
  have lv : IsZeroDimensionalOfDegree (v ≫ q) 2 := by
    rwa [← cq, ← Category.assoc, hv]
  have restricted := sep Z v hvClosed lv
  rw [← hv]
  exact composeTopSurj v c H lift restricted


set_option maxHeartbeats 1000000 in
/-- Original anticanonical sections separate a given length-two subscheme when
an actual subsystem through it is free off closed points and projects its free
open to dimension three. The integral pair through the test is constructed.
The original polarized proper map must be an isomorphism on an open met by
the free locus. The length-two test itself can be nonreduced. -/
theorem proper_separates_of_projected_dimension
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y Z : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsProjectiveVariety k (X ↘ Spec (.of k))]
    [Smooth (X ↘ Spec (.of k))] (dX : topologicalKrullDim X = 3)
    (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (anti : H ≅ sheafDual (canonicalBundle (X ↘ Spec (.of k)))) {l : ℕ}
    (vol : selfIntersectionNumber k (X ↘ Spec (.of k)) (𝟙 X) 3 dX.le H = 2 * (l : ℤ))
    (rank : l + 3 ≤ Module.finrank k (globalSectionsOverField k (X ↘ Spec (.of k)) H))
    (f : X ⟶ Y) [IsProper f] {m : ℕ} (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k m))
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
  obtain ⟨a,c,_,_,intD,intC,cartD,cartC,dC,inside,hit⟩ :=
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
  have lift := proper_pair_separates_test p dX H anti vol rank f o iso i tr pol t rt
  dsimp only at lift
  rw [ht] at lift
  have test := lift intD z rz
  try dsimp only at test
  rw [hz] at test
  have meetsC : ∃ w : C.subscheme, f ((C.subschemeι ≫ D.subschemeι) w) ∈ o := by
    obtain ⟨w,v,hv,eq⟩ := hit
    refine ⟨w,?_⟩
    change f (D.subschemeι (C.subschemeι w)) ∈ o
    rw [←eq]
    exact hv
  exact test dC intC meetsC r hr length inside


end FanoThreefolds.PanelE.GenusBound.Point
