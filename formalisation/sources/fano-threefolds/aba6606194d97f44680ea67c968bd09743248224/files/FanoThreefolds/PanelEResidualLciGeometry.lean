import FanoThreefolds.PanelEResidualRegularFirstMember
import FanoThreefolds.PanelEPrimitiveBaseGeometry
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.UFDExtension
import Mathlib.Algebra.Module.Submodule.Union
import StacksFrontier.Topology.Dimension.DimensionLEOne
import FanoThreefolds.PanelESectionPairSmooth
import FanoThreefolds.PanelEResidualStalkEqualityOpen
import FanoThreefolds.PanelEAssembly

section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace
open Stacks.NonvanishingOpen (nonvanishingOpen)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections (globalSectionsModule baseRingHom)
open MMP.Threefold.Bridges (systemSection pullTwist pulledSystem)

universe u
namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible globalSectionsModule MvPolynomial.gradedAlgebra
@[instance_reducible] noncomputable local instance exactBaseTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

/-- Dividing the complete system by its entire scheme-theoretic Cartier base
ideal leaves a section nonvanishing at every point, including points where
the ambient scheme is singular. -/
theorem fixedResidual_free_of_exact_base {S : Scheme.{u}} [IsIntegral S]
    (M G : S.Modules) [Stacks.Ample.IsInvertibleModule S M] [Stacks.Ample.IsInvertibleModule S G]
    (B : S.IdealSheafData) [cart : Stacks.Divisors.IsEffectiveCartierDivisor B]
    (equal : fixedCompleteBaseIdeal G = B) (e : M ⊗ Stacks.Divisors.divisorSheaf B ≅ G) (x : S) :
    ∃ v : Γ(M,⊤), x ∈ nonvanishingOpen S M v := by
  let J := fixedCompleteBaseIdeal M
  have onto := (fixedResidual_sections_bijective M G B equal.le e).surjective
  have contain : fixedCompleteBaseIdeal G ≤ B * J := by
    apply iSup_le
    intro t
    obtain ⟨v,rfl⟩ := onto t
    by_cases z : v = 0
    · rw [z,map_zero,zeroScheme_zero]; exact bot_le
    · rw [fixedResidual_zeroScheme_mul M G B e v z]
      exact fun U => Ideal.mul_mono_right ((le_iSup (fun a : Γ(M,⊤) => zeroScheme S M a) v :
        zeroScheme S M v ≤ J) U)
  have outside := fixedCartier_notMem_support_of_le_mul B J cart (equal ▸ contain) x
  have notAll : ¬ ∀ a : Γ(M,⊤), x ∈ (zeroScheme S M a).support := by
    simpa only [J, fixedCompleteBaseIdeal, Scheme.IdealSheafData.support_iSup, Closeds.mem_iInf] using outside
  obtain ⟨a,ha⟩ := not_forall.mp notAll
  exact ⟨a,(mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme M a x).mpr
    (fun h => ha (Scheme.IdealSheafData.mem_supportSet_iff_mem_support.mp h))⟩

private theorem boundedCurveDimension (v : WithBot ℕ∞) (pos : ¬ v ≤ 0) (lt : v < 2) : v = 1 := by
  induction v using WithBot.recBotCoe with
  | bot => exact (pos bot_le).elim
  | coe v =>
    induction v using ENat.recTopCoe with
    | top => norm_num at lt
    | coe n =>
      have hp : ¬ n ≤ 0 := by exact_mod_cast pos
      have hl : n < 2 := ENat.natCast_lt_natCast.mp (WithBot.coe_lt_coe.mp
        (show ((n : ℕ∞) : WithBot ℕ∞) < ((2 : ℕ∞) : WithBot ℕ∞) from lt))
      obtain rfl : n = 1 := by omega
      rfl

/-- A generated complete system of projective dimension at least two on a proper
integral variety has an integral nonzero member or is pulled back, over the
original field, by a dominant morphism to a proper integral curve. -/
theorem generatedCompleteSystem_integralMember_or_curve
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {S : Scheme.{u}}
    [S.Over (Spec (.of k))] [IsVariety k (S ↘ Spec (.of k))] [IsProper (S ↘ Spec (.of k))]
    (M : S.Modules) [Stacks.Ample.IsInvertibleModule S M]
    (rank : 3 ≤ Module.finrank k (globalSectionsOverField k (S ↘ Spec (.of k)) M))
    (free : ∀ x : S, ∃ a : Γ(M,⊤), x ∈ nonvanishingOpen S M a) :
    (∃ a : Γ(M,⊤), a ≠ 0 ∧ IsIntegral (zeroScheme S M a).subscheme) ∨
      ∃ (Y : Scheme.{u}) (q : Y ⟶ Spec (.of k)) (_ : IsIntegral Y) (_ : IsProper q),
        topologicalKrullDim Y = 1 ∧ ∃ (g : S ⟶ Y) (_ : IsDominant g),
          g ≫ q = S ↘ Spec (.of k) ∧ ∃ (L : Y.Modules) (_ : Stacks.Ample.IsInvertibleModule Y L),
            Nonempty ((Scheme.Modules.pullback g).obj L ≅ M) := by
  classical
  let p := S ↘ Spec (.of k)
  letI : IsIntegral S := (inferInstance : IsVariety k p).toIsIntegral
  letI := moduleFinite_sections_of_isProper p M
  rw [residualRank_globalSections M] at rank
  let n := Module.finrank k Γ(M,⊤) - 1
  have hn : 2 ≤ n := by dsimp [n]; omega
  have hdim : Module.finrank k Γ(M,⊤) = n+1 := by dsimp [n]; omega
  let v := Module.finBasisOfFinrankEq k Γ(M,⊤) hdim
  have onto : Function.Surjective (systemSection (k := k) (v : Fin (n+1) → Γ(M,⊤))) :=
    fun a => ⟨fun i => v.repr a i,(MMP.Threefold.Bridges.systemSection_apply _ _).trans (v.sum_repr a)⟩
  have generate : ⨆ c : Fin (n+1) → k, nonvanishingOpen S M (systemSection v c) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨a,ha⟩ := free x
    obtain ⟨c,rfl⟩ := onto a
    exact Opens.mem_iSup.mpr ⟨c,ha⟩
  let a := Pi.basisFun k (Fin (n+1))
  let j := projectedGeneratedMap a M (systemSection v) generate
  let P := AlgebraicGeometry.Proj (polyGrading k n)
  let pP := projToSpecCoeff k n
  let T := MMP.Threefold.Bridges.twistOne k n
  letI : Stacks.Ample.IsInvertibleModule P T :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf _
      (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k n) 1
  letI : IsProper pP := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k n
  have tri := projectedGeneratedMap_over a M (systemSection v) generate
  have jK : j ≫ pP = p := by
    change j ≫ projToSpecCoeff k n = _
    rw [Stacks.ProjectiveCohomology.projToSpecCoeff_eq_projModelToSpec]
    exact tri
  obtain ⟨e,coords⟩ := projectedGeneratedTuple_coordinates M v generate
  let l : Γ(pullTwist j,⊤) →ₗ[k] Γ(M,⊤) := {
    toFun x := e.hom.app ⊤ x
    map_add' x y := (e.hom.app ⊤).hom.map_add x y
    map_smul' z x := Scheme.Modules.Hom.app_smul e.hom (baseRingHom k S z) x }
  have ind : LinearIndependent k (pulledSystem j) := by
    apply LinearIndependent.of_comp l
    rw [show l ∘ pulledSystem j = (v : Fin (n+1) → Γ(M,⊤)) from funext coords]
    exact v.linearIndependent
  by_cases large : 2 ≤ topologicalKrullDim (closure (Set.range j))
  · left
    have dimUniv : 1 ≤ topologicalKrullDim (Set.univ : Set P) :=
      (by decide : (1 : WithBot ℕ∞) ≤ 2).trans
        (large.trans (topologicalKrullDim_le_of_subset (Set.subset_univ _)))
    obtain ⟨c,nz,itg,-,-⟩ := exists_projected_integral_hyperplane j tri large Set.univ
      Topology.IsConstructible.univ dimUniv
    let w := systemSection (pulledSystem j) c
    have wne : w ≠ 0 := by
      intro z
      apply nz
      funext a
      apply Fintype.linearIndependent_iff.mp ind c _ a
      exact (MMP.Threefold.Bridges.systemSection_apply _ _).symm.trans z
    have ene : e.hom.app ⊤ w ≠ 0 := by
      intro zero
      apply wne
      let E := ((_root_.SheafOfModules.evaluation S.ringCatSheaf (op (⊤ : S.Opens))).mapIso e).toLinearEquiv
      exact E.injective (zero.trans E.map_zero.symm)
    refine ⟨l w,ene,?_⟩
    have eq : zeroScheme S M (l w) = MMP.Threefold.Bridges.hyperplaneSection j c :=
      (Stacks.Divisors.zeroScheme_congr_iso e w).trans (MMP.Threefold.Bridges.zeroScheme_pulledSystem tri c)
    exact eq.symm ▸ itg
  · right
    let i := j.imageι
    let q := i ≫ pP
    let g := j.toImage
    letI : IsProper (j ≫ pP) := jK ▸ (inferInstanceAs (IsProper p))
    letI : IsProper j := IsProper.of_comp j pP
    letI : j.image.Over (Spec (.of k)) := ⟨q⟩
    letI : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion j.ker.subschemeι)
    letI : IsProper q := inferInstanceAs (IsProper (i ≫ pP))
    letI : IsProper (j.image ↘ Spec (.of k)) := (inferInstanceAs (IsProper q))
    letI : IsIntegral j.image := MMP.Mori.isIntegral_image j
    letI : IsDominant g := inferInstanceAs (IsDominant j.toImage)
    have fac : g ≫ i = j := j.toImage_imageι
    have gK : g ≫ q = p := (Category.assoc g i pP).symm.trans ((congrArg (· ≫ pP) fac).trans jK)
    have indI := residualFactor_independent g gK i (fac.symm ▸ ind)
    have dl : topologicalKrullDim j.image = 1 := by
      apply boundedCurveDimension _ (residualImage_positive_dimension (by omega : 0 < n) i indI)
      have ri : Set.range i = closure (Set.range j) := j.ker.range_subschemeι.trans j.support_ker
      rw [← topologicalKrullDim_range_eq i,ri]
      exact lt_of_not_ge large
    exact ⟨j.image,q,inferInstance,inferInstance,dl,g,inferInstance,gK,(Scheme.Modules.pullback i).obj T,
      isInvertible_pullbackObj i T,⟨(Scheme.Modules.pullbackComp g i).app T ≪≫
        (Scheme.Modules.pullbackCongr fac).app T ≪≫ e⟩⟩

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite

universe u
namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible
@[instance_reducible] noncomputable local instance cartierFirstTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

/-- A single original member on which the *complete scheme-theoretic* base ideal
is effective Cartier suffices for original anticanonical generation. The member
can be singular. A nonempty Cartier base on it is therefore impossible. -/
theorem anticanonicalGeneration_of_cartierBase_on_member
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s] (d : topologicalKrullDim X = 3) :
    let A := sheafDual (canonicalBundle s)
    letI invA : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s d
    let cls := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA
    Scheme.Modules.IsAmple X A → MMP.Mori.picardNumber s = 1 →
    IsGreatest {r : ℤ | 0 < r ∧ ∃ l : X.picardGroup, X.picardClass A cls = r • l} 1 →
    ∀ (t : A.sections), t.eval (op ⊤) ≠ 0 →
      let D := zeroScheme X A (t.eval (op ⊤))
      let G := (Scheme.Modules.pullback D.subschemeι).obj A
      letI := isInvertible_pullbackObj D.subschemeι A
      Stacks.Divisors.IsEffectiveCartierDivisor (fixedCompleteBaseIdeal G) →
      fixedCompleteBaseIdeal G = ⊤ ∧ Stacks.ProjectiveFromSections.GeneratesStalks (id : Γ(A,⊤) → Γ(A,⊤)) := by
  classical
  let A := sheafDual (canonicalBundle s)
  letI invA : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s d
  refine fun amp rho index t nz => ?_
  let D := zeroScheme X A (t.eval (op ⊤))
  let p := D.subschemeι ≫ s
  let G := (Scheme.Modules.pullback D.subschemeι).obj A
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj D.subschemeι A
  let B := fixedCompleteBaseIdeal G
  refine fun cart => ?_
  letI : Stacks.Divisors.IsEffectiveCartierDivisor B := cart
  letI : D.subscheme.Over (Spec (.of k)) := ⟨p⟩
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  letI : IsIntegral D.subscheme := primitiveAmpleMember_isIntegral s d A amp
    (indexOneAnticanonicalGenerator s d amp rho index) t nz
  letI : IsProper p := properCutProjection s D
  letI : IsVariety k p := { toIsIntegral := inferInstance }
  letI : IsProper (D.subscheme ↘ Spec (.of k)) := (inferInstanceAs (IsProper p))
  letI : IsVariety k (D.subscheme ↘ Spec (.of k)) := (inferInstanceAs (IsVariety k p))
  have reg := isRegularSection_of_eval_top_ne_zero A t nz
  have effD := (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X A t).2 reg
  have ds := topologicalKrullDim_subscheme_of_isEffectiveCartierDivisor k s D effD (d := 2) d
  have pos := selfIntersectionNumber_pos k p (𝟙 D.subscheme) 2 ds G
    (isAmple_pullback_of_isFinite D.subschemeι A amp)
  have square := (anticanonicalMember_square_and_irregularity s d A (Iso.refl A) amp t reg ds).1
  have rankG : 3 ≤ Module.finrank k (globalSectionsOverField k p G) := by
    change selfIntersectionNumber k p (𝟙 D.subscheme) 2 ds.le G =
      2 * (Module.finrank k (globalSectionsOverField k p G) : ℤ) - 4 at square
    omega
  letI : Nontrivial (globalSectionsOverField k p G) := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  obtain ⟨a,ha⟩ := exists_ne (0 : globalSectionsOverField k p G)
  let w := Stacks.SheafOfModules.sectionsOfTop G (a : Γ(G,⊤))
  have nw : w.eval (op ⊤) ≠ 0 := (Stacks.SheafOfModules.sectionsOfTop_eval_top G _).trans_ne ha
  obtain ⟨M,invM,⟨e⟩⟩ := exists_fixedResidual_line G w nw B cart le_rfl
  letI := invM
  have bij := fixedResidual_sections_bijective M G B le_rfl e
  let f := fixedResidualMultiply M B ≫ e.hom
  let linear : globalSectionsOverField k p M →ₗ[k] globalSectionsOverField k p G :=
    ((ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appLE ⊤ ⊤ (by simp)).hom).map
      ((SheafOfModules.evaluation D.subscheme.ringCatSheaf (op (⊤ : D.subscheme.Opens))).map f)).hom
  have rankM : 3 ≤ Module.finrank k (globalSectionsOverField k p M) :=
    (LinearEquiv.ofBijective linear bij).finrank_eq.symm ▸ rankG
  rcases generatedCompleteSystem_integralMember_or_curve M rankM
      (fixedResidual_free_of_exact_base M G B rfl e) with integral | pencil
  · obtain ⟨v,has,curve⟩ := integral
    exact anticanonicalGeneration_of_integralResidualMember s d A (Iso.refl A) amp t reg B M e le_rfl
      v has curve
  · obtain ⟨Y,q,intY,properY,dimY,g,dom,overK,L,invL,⟨line⟩⟩ := pencil
    letI := properY
    letI := dom
    letI := invL
    exact False.elim (anticanonicalMember_excludes_residualCurveMap s d amp rho index t nz B le_rfl
      q dimY g overK L ⟨whiskerRightIso line (Stacks.Divisors.divisorSheaf B) ≪≫ e⟩)

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory Opposite IsLocalRing

universe u
namespace FanoThreefolds.PanelE

/-- If the fibre class of an element of a two-generated local ideal is nonzero,
it can replace one of its two generators. -/
theorem primitive_element_in_two_generated_ideal {R : Type*} [CommRing R] [IsLocalRing R]
    (I : Ideal R) {t : R} (ht : t ∈ I) (basic : t ∉ maximalIdeal R * I)
    (two : ∃ a b : R, I = Ideal.span {a,b}) : ∃ w : R, I = Ideal.span {t,w} := by
  obtain ⟨a,b,hab⟩ := two
  have ha : a ∈ I := by rw [hab]; exact Ideal.subset_span (by simp)
  have hb : b ∈ I := by rw [hab]; exact Ideal.subset_span (by simp)
  obtain ⟨c,d,coeff⟩ := Ideal.mem_span_pair.mp (hab ▸ ht)
  have replace (a b c d : R) (ha : a ∈ I) (hb : b ∈ I) (hab : I = Ideal.span {a,b})
      (eqn : c*a + d*b = t) (unit : IsUnit c) : I = Ideal.span {t,b} := by
    let J := Ideal.span ({t,b} : Set R)
    have jt : t ∈ J := Ideal.subset_span (by simp)
    have jb : b ∈ J := Ideal.subset_span (by simp)
    have ja : a ∈ J := (J.unit_mul_mem_iff_mem unit).mp (by
      have h := J.sub_mem jt (J.mul_mem_left d jb)
      rwa [← eqn,add_sub_cancel_right] at h)
    apply le_antisymm
    · rw [hab,Ideal.span_insert a {b}]
      exact sup_le ((Ideal.span_singleton_le_iff_mem J).mpr ja) ((Ideal.span_singleton_le_iff_mem J).mpr jb)
    · rw [Ideal.span_insert t {b}]
      exact sup_le ((Ideal.span_singleton_le_iff_mem I).mpr ht) ((Ideal.span_singleton_le_iff_mem I).mpr hb)
  by_cases hc : c ∈ maximalIdeal R
  · have hd : d ∉ maximalIdeal R := fun h => basic (coeff ▸
      (maximalIdeal R * I).add_mem (Ideal.mul_mem_mul hc ha) (Ideal.mul_mem_mul h hb))
    exact ⟨a,replace b a d c hb ha (hab.trans (congrArg Ideal.span (Set.pair_comm a b)))
      ((add_comm _ _).trans coeff) (notMem_maximalIdeal.mp hd)⟩
  · exact ⟨b,replace a b c d ha hb hab coeff (notMem_maximalIdeal.mp hc)⟩

/-- The complete base scheme pulls back as a scheme along any morphism for
which every section upstairs comes from the given invertible sheaf. -/
theorem completeBaseIdeal_comap_of_onto {X Y : Scheme.{u}} (i : Y ⟶ X) (A : X.Modules)
    [Stacks.Ample.IsInvertibleModule X A] (onto : Function.Surjective (pullbackGlobalSections i A)) :
    let G := (Scheme.Modules.pullback i).obj A
    letI := isInvertible_pullbackObj i A
    (fixedCompleteBaseIdeal A).comap i = fixedCompleteBaseIdeal G := by
  let G := (Scheme.Modules.pullback i).obj A
  letI := isInvertible_pullbackObj i A
  change (⨆ a : Γ(A,⊤), zeroScheme X A a).comap i = ⨆ b : Γ(G,⊤), zeroScheme Y G b
  rw [(Scheme.IdealSheafData.map_gc i).l_iSup]
  apply le_antisymm
  · refine iSup_le fun a => ?_
    rw [← Stacks.Divisors.zeroScheme_pullback i A a]
    exact le_iSup _ (pullbackGlobalSections i A a)
  · refine iSup_le fun b => ?_
    obtain ⟨a,rfl⟩ := onto b
    exact (Stacks.Divisors.zeroScheme_pullback i A a).le.trans
      (le_iSup (fun u : Γ(A,⊤) => (zeroScheme X A u).comap i) a)

/-- A first cut whose equation is primitive in every two-generated base stalk
has a Cartier base on the cut, provided the base misses its generic point.
The calculation takes place on the given closed subscheme. -/
theorem cartier_restriction_of_primitive_equation {X : Scheme.{u}} (I D : X.IdealSheafData)
    [IsIntegral D.subscheme] [IsLocallyNoetherian D.subscheme]
    (generic : AlgebraicGeometry.IdealSheafData.stalk (I.comap D.subschemeι)
      (genericPoint D.subscheme) = ⊤)
    (primitive : ∀ y : D.subscheme, y ∈ (I.comap D.subschemeι).support →
      let x := D.subschemeι y
      let J := AlgebraicGeometry.IdealSheafData.stalk I x
      (∃ a b : X.presheaf.stalk x, J = Ideal.span {a,b}) ∧
      ∃ t ∈ J, AlgebraicGeometry.IdealSheafData.stalk D x = Ideal.span {t} ∧
        t ∉ maximalIdeal (X.presheaf.stalk x) * J) :
    Stacks.Divisors.IsEffectiveCartierDivisor (I.comap D.subschemeι) := by
  set B := I.comap D.subschemeι
  apply isEffectiveCartierDivisor_of_stalk_regular_principal B
  intro y hy
  let x := D.subschemeι y
  let f := (D.subschemeι.stalkMap y).hom
  let J := AlgebraicGeometry.IdealSheafData.stalk I x
  obtain ⟨two,t,ht,cut,good⟩ := primitive y hy
  obtain ⟨w,eqn⟩ := primitive_element_in_two_generated_ideal J ht good two
  have kernel : RingHom.ker f = AlgebraicGeometry.IdealSheafData.stalk D x :=
    (AlgebraicGeometry.IdealSheafData.stalk_ker_of_isClosedImmersion D.subschemeι y).symm.trans
      (congrArg (fun K : X.IdealSheafData => AlgebraicGeometry.IdealSheafData.stalk K x) D.ker_subschemeι)
  have zero : f t = 0 := RingHom.mem_ker.mp ((kernel.trans cut).symm ▸ Ideal.mem_span_singleton_self t)
  have eqJ : AlgebraicGeometry.IdealSheafData.stalk B y = Ideal.span {f w} := by
    change AlgebraicGeometry.IdealSheafData.stalk (I.comap D.subschemeι) y = _
    rw [AlgebraicGeometry.stalk_comap]
    change Ideal.map f J = _
    rw [eqn,Ideal.map_span,Set.image_insert_eq,Set.image_singleton,zero]
    simp
  refine ⟨f w,isRegular_iff_ne_zero.mpr (fun z => ?_),eqJ⟩
  have bot : AlgebraicGeometry.IdealSheafData.stalk B y = ⊥ := by simpa [z] using eqJ
  have sp : genericPoint D.subscheme ⤳ y := (genericPoint_spec D.subscheme).specializes trivial
  have h := idealStalk_generization B sp
  rw [bot,Ideal.map_bot,generic] at h
  exact top_ne_bot h

end FanoThreefolds.PanelE

end

section

open Set TopologicalSpace

namespace FanoThreefolds.PanelE

/-- Linear avoidance over a curve. The two open loci are those where one
specified vector has nonzero fibre and where two specified vectors are
independent in the fibre. The fibres may have different residue fields. -/
theorem originalVector_avoids_curve_fibres
    {k V Z : Type*} [Field k] [Infinite k] [AddCommGroup V] [Module k V]
    [TopologicalSpace Z] [T0Space Z] [QuasiSober Z] [NoetherianSpace Z]
    (dim : topologicalKrullDim Z ≤ 1) (zeroFibre : Z → Submodule k V)
    (oneFibre : Z → V → Submodule k V)
    (oneProper : ∀ x v, oneFibre x v ≠ ⊤)
    (sub : ∀ x v, zeroFibre x ≤ oneFibre x v)
    (self : ∀ x v, v ∈ oneFibre x v)
    (openOne : ∀ v, IsOpen {x | v ∉ zeroFibre x})
    (openTwo : ∀ v w, IsOpen {x | v ∉ zeroFibre x ∧ w ∉ oneFibre x v}) :
    ∃ v : V, ∀ x : Z, v ∉ zeroFibre x := by
  classical
  let G := irreducibleComponents Z
  letI : Finite G := NoetherianSpace.finite_irreducibleComponents.to_subtype
  choose η gen using fun C : G => QuasiSober.sober C.2.1 (isClosed_of_mem_irreducibleComponents _ C.2)
  have strict (x : Z) : zeroFibre x ≠ ⊤ := fun h =>
    oneProper x 0 (top_unique (h ▸ sub x 0))
  obtain ⟨v,hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun C : G => zeroFibre (η C)) (fun C => strict (η C))
  let P := {x : Z | v ∉ zeroFibre x}
  have finiteP : Pᶜ.Finite := Stacks.Topology.Dimension.finite_of_not_irreducibleComponent_subset
    dim (openOne v).isClosed_compl (fun C hc all => (all (gen (⟨C,hc⟩ : G)).mem) (hv ⟨C,hc⟩))
  letI : Finite (Pᶜ : Set Z) := finiteP.to_subtype
  let B : G ⊕ (Pᶜ : Set Z) → Submodule k V :=
    Sum.elim (fun C => oneFibre (η C) v) (fun x => zeroFibre x.1)
  obtain ⟨w,hw⟩ := Submodule.exists_forall_notMem_of_forall_ne_top B (fun a => by
    cases a with
    | inl C => exact oneProper _ _
    | inr x => exact strict _)
  have disjoint (x : Z) (dead : v ∈ zeroFibre x) : w ∉ zeroFibre x :=
    hw (Sum.inr ⟨x,fun live => live dead⟩)
  let T := {x : Z | v ∉ zeroFibre x ∧ w ∉ oneFibre x v}
  have finiteT : Tᶜ.Finite := Stacks.Topology.Dimension.finite_of_not_irreducibleComponent_subset
    dim (openTwo v w).isClosed_compl (fun C hc all =>
      (all (gen (⟨C,hc⟩ : G)).mem) ⟨hv ⟨C,hc⟩,hw (Sum.inl ⟨C,hc⟩)⟩)
  let bad (x : Z) := {c : k | v + c • w ∈ zeroFibre x}
  have tiny (x : Z) : (bad x).Subsingleton := by
    intro a ha b hb
    by_contra different
    have h : (a-b) • w ∈ zeroFibre x := by
      rw [sub_smul]
      have d := (zeroFibre x).sub_mem ha hb
      change (v + a • w) - (v + b • w) ∈ zeroFibre x at d
      simpa only [add_sub_add_left_eq_sub] using d
    have deadW := ((zeroFibre x).smul_mem_iff (sub_ne_zero.mpr different)).mp h
    exact disjoint x (((zeroFibre x).add_mem_iff_left ((zeroFibre x).smul_mem a deadW)).mp ha) deadW
  obtain ⟨c,avoid⟩ := (finiteT.biUnion fun x _ => (tiny x).finite).exists_notMem
  refine ⟨v+c • w,fun x dead => ?_⟩
  by_cases h : x ∈ T
  · obtain ⟨vLive,wLive⟩ := h
    by_cases z : c = 0
    · exact vLive (by simpa [z] using dead)
    · exact wLive (((oneFibre x v).smul_mem_iff z).mp
        (((oneFibre x v).add_mem_iff_right (self x v)).mp ((sub x v) dead)))
  · exact avoid (Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨h,dead⟩⟩)

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace IsLocalRing
open Stacks.ImmersionEvaluationSurjective (baseGerm)

universe u
namespace FanoThreefolds.PanelE

/-- A nonprincipal finite local ideal cannot be generated by one section modulo
its maximal-ideal multiple. -/
theorem localBase_not_le_one_generator {R : Type*} [CommRing R] [IsLocalRing R]
    {I : Ideal R} (fg : I.FG) (nonprincipal : ¬ I.IsPrincipal) {v : R} (hv : v ∈ I) :
    ¬ I ≤ Ideal.span {v} ⊔ maximalIdeal R * I := by
  intro h
  have hle := Submodule.le_of_le_smul_of_le_jacobson_bot fg (maximalIdeal_le_jacobson (⊥ : Ideal R))
    (N := Ideal.span {v}) (by simpa only [Ideal.smul_eq_mul] using h)
  exact nonprincipal ⟨v,le_antisymm hle ((Ideal.span_singleton_le_iff_mem I).mpr hv)⟩

private theorem lci_pair_span_le {R : Type*} [CommRing R] {J : Ideal R} {a b : R}
    (ha : a ∈ J) (hb : b ∈ J) : Ideal.span ({a,b} : Set R) ≤ J := by
  rw [Ideal.span_insert a {b}]
  exact sup_le ((Ideal.span_singleton_le_iff_mem J).mpr ha) ((Ideal.span_singleton_le_iff_mem J).mpr hb)

/-- Two specified elements generate a nonprincipal, two-generated local ideal
precisely when their successive fibre classes are independent. -/
theorem localBase_pair_generates_iff {R : Type*} [CommRing R] [IsLocalRing R]
    {I : Ideal R} (fg : I.FG) (nonprincipal : ¬ I.IsPrincipal)
    (two : ∃ a b : R, I = Ideal.span {a,b}) {v w : R} (hv : v ∈ I) (hw : w ∈ I) :
    I = Ideal.span {v,w} ↔ v ∉ maximalIdeal R * I ∧ w ∉ Ideal.span {v} ⊔ maximalIdeal R * I := by
  constructor
  · intro gen
    constructor
    · intro z
      apply localBase_not_le_one_generator fg nonprincipal hw
      let A : Ideal R := Ideal.span {w}
      let M := maximalIdeal R * I
      have zv : M ≤ A ⊔ M := le_sup_right
      have zw : A ≤ A ⊔ M := le_sup_left
      exact gen.le.trans (lci_pair_span_le (zv z) (zw (Ideal.mem_span_singleton_self w)))
    · intro z
      apply localBase_not_le_one_generator fg nonprincipal hv
      have left : Ideal.span {v} ≤ Ideal.span {v} ⊔ maximalIdeal R * I := le_sup_left
      exact gen.le.trans (lci_pair_span_le (left (Ideal.mem_span_singleton_self v)) z)
  · rintro ⟨nv,nw⟩
    obtain ⟨b,gen⟩ := primitive_element_in_two_generated_ideal I hv nv two
    have hb : b ∈ I := by rw [gen]; exact Ideal.subset_span (by simp)
    obtain ⟨c,d,eqn⟩ := Ideal.mem_span_pair.mp (gen ▸ hw)
    have unit : IsUnit d := notMem_maximalIdeal.mp (fun hd => by
      apply nw
      have left : Ideal.span {v} ≤ Ideal.span {v} ⊔ maximalIdeal R * I := le_sup_left
      have right : maximalIdeal R * I ≤ Ideal.span {v} ⊔ maximalIdeal R * I := le_sup_right
      rw [← eqn]
      exact (Ideal.span {v} ⊔ maximalIdeal R * I).add_mem
        (left ((Ideal.span {v}).mul_mem_left c (Ideal.mem_span_singleton_self v)))
        (right (Ideal.mul_mem_mul hd hb)))
    let J := Ideal.span ({v,w} : Set R)
    have jv : v ∈ J := Ideal.subset_span (by simp)
    have jw : w ∈ J := Ideal.subset_span (by simp)
    have jb : b ∈ J := (J.unit_mul_mem_iff_mem unit).mp (by
      have h := J.sub_mem jw (J.mul_mem_left c jv)
      rwa [← eqn,add_sub_cancel_left] at h)
    exact le_antisymm (gen.le.trans (lci_pair_span_le jv jb)) (lci_pair_span_le hv hw)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Coefficients of the original sections in one local line-bundle frame give
a linear map to the actual local ring, before passing to any jet quotient. -/
noncomputable def originalBaseCoefficient {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (A : X.Modules) (x : X) (f : PairAffineFrame A x) :
    letI : Algebra k (X.presheaf.stalk x) := (baseGerm s x).toAlgebra
    globalSectionsOverField k s A →ₗ[k] X.presheaf.stalk x := by
  letI : Algebra k (X.presheaf.stalk x) := (baseGerm s x).toAlgebra
  let act (r : Γ(X,⊤)) (t : Γ(A,⊤)) := r • t
  refine { toFun := fun t => pairFrameGerm A f.chart f.equiv x f.mem t,
           map_add' := fun t w => ?_, map_smul' := fun b t => ?_ }
  · simp only [pairFrameGerm,map_add]
  · have scalar : (b • t : globalSectionsOverField k s A) = act (pairGroundTop s b) t := by
      change act (((Scheme.ΓSpecIso (.of k)).inv ≫ s.appLE ⊤ ⊤ (by simp)).hom b) t = _
      exact congrArg (fun z : Γ(X,⊤) => act z t)
        (ConcreteCategory.congr_hom (appLE_top_top_eq_appTop s (by simp)) ((Scheme.ΓSpecIso (.of k)).inv b))
    change pairFrameGerm A f.chart f.equiv x f.mem (b • t : globalSectionsOverField k s A) =
      b • pairFrameGerm A f.chart f.equiv x f.mem t
    rw [scalar]
    unfold act pairFrameGerm
    rw [Scheme.Modules.map_smul,f.equiv.map_smul,smul_eq_mul,map_mul,Algebra.smul_def]
    congr 1
    exact germ_pairGroundOn s f.chart.1 x f.mem b

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace IsLocalRing Set
open Stacks.ImmersionEvaluationSurjective (baseGerm)

universe u
namespace FanoThreefolds.PanelE

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

private theorem lci_stalk_noetherian {X : Scheme.{u}} [IsLocallyNoetherian X] (x : X) :
    IsNoetherianRing (X.presheaf.stalk x) := inferInstance

/-- On a complete one-dimensional base scheme whose ideal locally needs exactly
two generators, there is a single original section forming part of a minimal
generating pair for its ideal at every point. -/
theorem exists_original_basic_section_on_lci_base {k : Type u} [Field k] [Infinite k]
    {X : Scheme.{u}} [IsNoetherian X] (s : X ⟶ Spec (.of k)) (A : X.Modules)
    [Stacks.Ample.IsInvertibleModule X A] :
    let I := fixedCompleteBaseIdeal A
    topologicalKrullDim I.subscheme ≤ 1 →
    (∀ x ∈ I.support, let J := AlgebraicGeometry.IdealSheafData.stalk I x
      (∃ a b : X.presheaf.stalk x, J = Ideal.span {a,b}) ∧ ¬ J.IsPrincipal) →
    ∃ t : Γ(A,⊤), ∀ x ∈ I.support,
      ¬ AlgebraicGeometry.IdealSheafData.stalk (zeroScheme X A t) x ≤
        maximalIdeal (X.presheaf.stalk x) * AlgebraicGeometry.IdealSheafData.stalk I x := by
  classical
  intro I dim two
  let Z := I.subscheme
  let ι := I.subschemeι
  letI : IsLocallyNoetherian X := (inferInstance : AlgebraicGeometry.IsNoetherian X).toIsLocallyNoetherian
  letI : CompactSpace X := (inferInstance : AlgebraicGeometry.IsNoetherian X).toCompactSpace
  letI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian I.subschemeι
  letI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace I.subschemeι
  letI : AlgebraicGeometry.IsNoetherian Z := {}
  letI : NoetherianSpace Z := inferInstanceAs (NoetherianSpace I.subscheme)
  let V := globalSectionsOverField k s A
  let R (z : Z) := X.presheaf.stalk (ι z)
  letI (z : Z) : Algebra k (R z) := (baseGerm s (ι z)).toAlgebra
  let J (z : Z) : Ideal (R z) := AlgebraicGeometry.IdealSheafData.stalk I (ι z)
  let f (z : Z) := pairFrameAt A (ι z)
  let e (z : Z) : V →ₗ[k] R z := originalBaseCoefficient s A (ι z) (f z)
  have aff (z : Z) : ι z ∈ I.support := z.2
  have finiteJ (z : Z) : (J z).FG := by
    letI : IsNoetherianRing (R z) := lci_stalk_noetherian (ι z)
    exact Ideal.fg_of_isNoetherianRing (J z)
  have gen (z : Z) : J z = Ideal.span (range (e z)) :=
    Stacks.Chow.BertiniChain.stalk_familyCut_eq_span A (id : Γ(A,⊤) → Γ(A,⊤)) (ι z)
      (f z).chart (f z).mem (f z).equiv
  have contained (z : Z) (v : V) : e z v ∈ J z := by
    rw [gen]; exact Ideal.subset_span (Set.mem_range_self v)
  have vStalk (z : Z) (v : V) :
      AlgebraicGeometry.IdealSheafData.stalk (zeroScheme X A v) (ι z) = Ideal.span {e z v} :=
    Stacks.Divisors.stalk_zeroScheme_eq_span_germ A v (f z).chart (f z).equiv _ rfl (ι z) (f z).mem
  let K (z : Z) : Submodule k V := ((maximalIdeal (R z) * J z).restrictScalars k).comap (e z)
  let P (z : Z) (v : V) : Submodule k V :=
    ((Ideal.span {e z v} ⊔ maximalIdeal (R z) * J z : Ideal (R z)).restrictScalars k).comap (e z)
  have proper (z : Z) (v : V) : P z v ≠ ⊤ := by
    intro all
    apply localBase_not_le_one_generator (finiteJ z) (two (ι z) (aff z)).2 (contained z v)
    calc J z = Ideal.span (range (e z)) := gen _
         _ ≤ _ := Ideal.span_le.mpr (by rintro _ ⟨u,rfl⟩; exact
           (show u ∈ P z v from all ▸ Submodule.mem_top))
  have pair (v w : V) : IsOpen {z : Z | v ∉ K z ∧ w ∉ P z v} := by
    let E := zeroScheme X A v ⊔ zeroScheme X A w
    have hE : E ≤ I := sup_le
      (le_iSup (fun t : Γ(A,⊤) => zeroScheme X A t) v)
      (le_iSup (fun t : Γ(A,⊤) => zeroScheme X A t) w)
    have eq : {z : Z | v ∉ K z ∧ w ∉ P z v} =
        ι ⁻¹' {x : X | AlgebraicGeometry.IdealSheafData.stalk E x = AlgebraicGeometry.IdealSheafData.stalk I x} := by
      ext z
      change (e z v ∉ maximalIdeal (R z) * J z ∧ e z w ∉ Ideal.span {e z v} ⊔ maximalIdeal (R z) * J z) ↔
        AlgebraicGeometry.IdealSheafData.stalk (zeroScheme X A v ⊔ zeroScheme X A w) (ι z) = J z
      rw [AlgebraicGeometry.IdealSheafData.stalk_sup,vStalk,vStalk,← Ideal.span_insert]
      exact (localBase_pair_generates_iff (finiteJ z) (two _ (aff z)).2
        (two _ (aff z)).1 (contained z v) (contained z w)).symm.trans eq_comm
    rw [eq]
    exact (isOpen_equalBaseStalks E I hE).preimage ι.continuous
  have single (v : V) : IsOpen {z : Z | v ∉ K z} := by
    have eq : {z : Z | v ∉ K z} = ⋃ w : V, {z : Z | v ∉ K z ∧ w ∉ P z v} := by
      ext z
      simp only [mem_setOf_eq,mem_iUnion]
      constructor
      · intro u
        obtain ⟨w,hw⟩ := SetLike.exists_notMem_of_ne_top (P z v) (proper z v) rfl
        exact ⟨w,u,hw⟩
      · rintro ⟨_,u,-⟩
        exact u
    rw [eq]; exact isOpen_iUnion (pair v)
  have incl (z : Z) (v : V) : K z ≤ P z v := by
    intro u hu
    change e z u ∈ maximalIdeal (R z) * J z at hu
    change e z u ∈ Ideal.span {e z v} ⊔ maximalIdeal (R z) * J z
    exact (show maximalIdeal (R z) * J z ≤ Ideal.span {e z v} ⊔ maximalIdeal (R z) * J z
      from le_sup_right) hu
  have self (z : Z) (v : V) : v ∈ P z v := by
    change e z v ∈ Ideal.span {e z v} ⊔ maximalIdeal (R z) * J z
    exact (show Ideal.span {e z v} ≤ Ideal.span {e z v} ⊔ maximalIdeal (R z) * J z
      from le_sup_left) (Ideal.mem_span_singleton_self _)
  obtain ⟨t,ht⟩ := originalVector_avoids_curve_fibres (k := k) (V := ↥V) (Z := ↥Z)
    dim K P proper incl self single pair
  refine ⟨t,fun x hx => ?_⟩
  let z : Z := ⟨x,hx⟩
  change ¬ AlgebraicGeometry.IdealSheafData.stalk (zeroScheme X A t) (ι z) ≤
    maximalIdeal (R z) * J z
  rw [vStalk z t,Ideal.span_singleton_le_iff_mem]
  exact ht z

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace IsLocalRing

universe u
namespace FanoThreefolds.PanelE

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

private theorem curveBase_misses_surface_generic {X : Scheme.{u}}
    (I D : X.IdealSheafData) [IsIntegral D.subscheme]
    (small : topologicalKrullDim I.subscheme ≤ 1) (surface : topologicalKrullDim D.subscheme = 2) :
    AlgebraicGeometry.IdealSheafData.stalk (I.comap D.subschemeι) (genericPoint D.subscheme) = ⊤ := by
  apply (AlgebraicGeometry.IdealSheafData.stalk_eq_top_iff_not_mem_support _ _).2
  rw [Scheme.IdealSheafData.support_comap]
  intro hit
  have contained : Set.range D.subschemeι ⊆ (I.support : Set X) := by
    rintro _ ⟨y,rfl⟩
    exact ((genericPoint_specializes y).map D.subschemeι.continuous).mem_closed I.support.isClosed hit
  have bound := topologicalKrullDim_le_of_subset contained
  rw [topologicalKrullDim_range_eq D.subschemeι,← I.range_subschemeι,
    topologicalKrullDim_range_eq I.subschemeι,surface] at bound
  exact (by decide : ¬ (2 : WithBot ℕ∞) ≤ 1) (bound.trans small)

/-- The base ideal of a scheme of dimension at most one lying on an integral
Cartier surface is nonprincipal at every base point. -/
theorem curveBase_stalk_not_principal {X : Scheme.{u}} [IsIntegral X]
    (I D : X.IdealSheafData) (div : Stacks.Divisors.IsEffectiveCartierDivisor D) [IsIntegral D.subscheme]
    (le : D ≤ I) (small : topologicalKrullDim I.subscheme ≤ 1) (ds : topologicalKrullDim D.subscheme = 2) :
    ∀ x ∈ I.support, ¬ (AlgebraicGeometry.IdealSheafData.stalk I x).IsPrincipal := by
  intro x hx pr
  have dx := Scheme.IdealSheafData.support_antitone le hx
  obtain ⟨y,rfl⟩ : x ∈ Set.range D.subschemeι := D.range_subschemeι.symm ▸ dx
  let x := D.subschemeι y
  let q := (D.subschemeι.stalkMap y).hom
  let P := AlgebraicGeometry.IdealSheafData.stalk D x
  let J := AlgebraicGeometry.IdealSheafData.stalk I x
  have kerQ : RingHom.ker q = P :=
    (AlgebraicGeometry.IdealSheafData.stalk_ker_of_isClosedImmersion D.subschemeι y).symm.trans
      (congrArg (fun K : X.IdealSheafData => AlgebraicGeometry.IdealSheafData.stalk K x) D.ker_subschemeι)
  have sub : P ≤ J := AlgebraicGeometry.IdealSheafData.stalk_mono le x
  have proper : J ≠ ⊤ := fun h => (AlgebraicGeometry.IdealSheafData.stalk_eq_top_iff_not_mem_support I x).1 h hx
  obtain ⟨v,reg,hp⟩ := Stacks.Divisors.exists_isRegular_stalk_eq_span_of_isEffectiveCartierDivisor D div x
  have prime : Prime v := (Ideal.span_singleton_prime (isRegular_iff_ne_zero.mp reg)).1
    ((kerQ.trans hp) ▸ RingHom.ker_isPrime q)
  have hP : P = Ideal.span {v} := hp
  change J.IsPrincipal at pr
  obtain ⟨a,principal⟩ := pr
  have hJ : J = Ideal.span {a} := principal
  have vp : v ∈ P := by rw [hP]; exact Ideal.mem_span_singleton_self _
  have memV : v ∈ J := sub vp
  rw [hJ] at memV
  obtain ⟨c,eqn⟩ := Ideal.mem_span_singleton.mp memV
  have nonunit : ¬ IsUnit a := fun au => proper (hJ.trans (Ideal.span_singleton_eq_top.mpr au))
  have cu := (prime.irreducible.isUnit_or_isUnit eqn).resolve_left nonunit
  have memA : a ∈ P := (P.unit_mul_mem_iff_mem cu).mp (by
    rw [mul_comm,← eqn]; exact vp)
  have jle : J ≤ P := hJ.le.trans ((Ideal.span_singleton_le_iff_mem P).mpr memA)
  have bot : AlgebraicGeometry.IdealSheafData.stalk (I.comap D.subschemeι) y = ⊥ := by
    rw [AlgebraicGeometry.stalk_comap]
    exact (Ideal.map_eq_bot_iff_le_ker q).mpr (jle.trans_eq kerQ.symm)
  have h := idealStalk_generization (I.comap D.subschemeι) (genericPoint_specializes y)
  rw [bot,Ideal.map_bot,curveBase_misses_surface_generic I D small ds] at h
  exact top_ne_bot h

local elab "lciMemberRestriction%" : term =>
  Lean.Meta.mkConstWithFreshMVarLevels (Lean.mkPrivateNameCore
    `FanoThreefolds.PanelEAnticanonical `FanoThreefolds.PanelE.firstAnticanonicalRestriction)

/-- If the complete scheme-theoretic anticanonical base is locally defined by
two elements on the original threefold, the anticanonical bundle is globally
generated. No reducedness, choice of a surface, or smoothness of a first
member is required. -/
theorem anticanonicalGeneration_of_twoGenerated_originalBase
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s] (dim : topologicalKrullDim X = 3) :
    let A := sheafDual (canonicalBundle s)
    letI invA : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
    let cls := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA
    Scheme.Modules.IsAmple X A → MMP.Mori.picardNumber s = 1 →
    IsGreatest {r : ℤ | 0 < r ∧ ∃ l : X.picardGroup, X.picardClass A cls = r • l} 1 →
    (∀ x ∈ (fixedCompleteBaseIdeal A).support, ∃ u v : X.presheaf.stalk x,
      AlgebraicGeometry.IdealSheafData.stalk (fixedCompleteBaseIdeal A) x = Ideal.span {u,v}) →
    Stacks.ProjectiveFromSections.GeneratesStalks (id : Γ(A,⊤) → Γ(A,⊤)) := by
  classical
  let A := sheafDual (canonicalBundle s)
  letI invA : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
  refine fun ample rho index two => ?_
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian X := {}
  let I := fixedCompleteBaseIdeal A
  have small := anticanonicalBaseSubscheme_dimension_le_one s dim ample rho index I.subscheme I.subschemeι
    ((fixedCompleteBaseIdeal_le_iff A I).mp le_rfl)
  obtain ⟨t₀,b,ht₀,_,reg₀,_⟩ := exists_anticanonicalRegularPair s dim ample rho index
  let generators := indexOneAnticanonicalGenerator s dim ample rho index
  have integral (t : A.sections) (nz : t.eval (op ⊤) ≠ 0) :=
    primitiveAmpleMember_isIntegral s dim A ample generators t nz
  have divisor (t : A.sections) (nz : t.eval (op ⊤) ≠ 0) :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X A t).2 (isRegularSection_of_eval_top_ne_zero A t nz)
  let D₀ := zeroScheme X A (t₀.eval (op ⊤))
  letI : IsIntegral D₀.subscheme := integral t₀ ht₀
  have nonprincipal := curveBase_stalk_not_principal I D₀ (divisor t₀ ht₀)
    (le_iSup (fun a : Γ(A,⊤) => zeroScheme X A a) _) small
    (topologicalKrullDim_subscheme_of_isEffectiveCartierDivisor k s D₀ (divisor t₀ ht₀) (d := 2) dim)
  obtain ⟨v,hv⟩ := exists_original_basic_section_on_lci_base s A small (fun x hx => ⟨two x hx,nonprincipal x hx⟩)
  have pick : ∃ t : A.sections, t.eval (op ⊤) ≠ 0 ∧ ∀ x ∈ I.support,
      ¬ AlgebraicGeometry.IdealSheafData.stalk (zeroScheme X A (t.eval (op ⊤))) x ≤
        maximalIdeal (X.presheaf.stalk x) * AlgebraicGeometry.IdealSheafData.stalk I x := by
    by_cases z : v = 0
    · refine ⟨t₀,ht₀,fun x hx _ => hv x hx ?_⟩
      have bot : AlgebraicGeometry.IdealSheafData.stalk (⊥ : X.IdealSheafData) x = ⊥ := by
        rw [AlgebraicGeometry.IdealSheafData.stalk]
        refine bot_unique (iSup_le fun U => iSup_le fun hxU => ?_)
        change (⊥ : Ideal Γ(X,U.1)).map (X.presheaf.germ U.1 x hxU).hom ≤ ⊥
        simp only [Ideal.map_bot, le_refl]
      rw [z,zeroScheme_zero,bot]
      exact bot_le
    · refine ⟨Stacks.SheafOfModules.sectionsOfTop A v,(Stacks.SheafOfModules.sectionsOfTop_eval_top A _).trans_ne z,?_⟩
      simpa only [Stacks.SheafOfModules.sectionsOfTop_eval_top] using hv
  obtain ⟨t,nz,primitive⟩ := pick
  let D := zeroScheme X A (t.eval (op ⊤))
  letI : IsIntegral D.subscheme := integral t nz
  letI : IsLocallyNoetherian D.subscheme := LocallyOfFiniteType.isLocallyNoetherian D.subschemeι
  have ds := topologicalKrullDim_subscheme_of_isEffectiveCartierDivisor k s D (divisor t nz) (d := 2) dim
  have cart : Stacks.Divisors.IsEffectiveCartierDivisor (I.comap D.subschemeι) := by
    apply cartier_restriction_of_primitive_equation I D (curveBase_misses_surface_generic I D small ds)
    intro y hy
    let x := D.subschemeι y
    have hx : x ∈ I.support := by
      rw [Scheme.IdealSheafData.support_comap] at hy
      exact hy
    obtain ⟨a,_,gen⟩ := Stacks.Divisors.exists_isRegular_stalk_eq_span_of_isEffectiveCartierDivisor D (divisor t nz) x
    have sub : AlgebraicGeometry.IdealSheafData.stalk D x ≤ AlgebraicGeometry.IdealSheafData.stalk I x :=
      AlgebraicGeometry.IdealSheafData.stalk_mono (le_iSup (fun u : Γ(A,⊤) => zeroScheme X A u) _) x
    have inD : a ∈ AlgebraicGeometry.IdealSheafData.stalk D x := by
      rw [gen]
      exact Ideal.mem_span_singleton_self a
    refine ⟨two x hx,a,sub inD,gen,fun h => primitive x hx ?_⟩
    change AlgebraicGeometry.IdealSheafData.stalk D x ≤ _
    exact gen.le.trans ((Ideal.span_singleton_le_iff_mem _).mpr h)
  obtain ⟨onto,_,_⟩ := lciMemberRestriction% s dim A (Iso.refl A) ample t
    (isRegularSection_of_eval_top_ne_zero A t nz)
  exact (anticanonicalGeneration_of_cartierBase_on_member s dim ample rho index t nz
    ((completeBaseIdeal_comap_of_onto D.subschemeι A onto) ▸ cart)).2

end FanoThreefolds.PanelE

end

