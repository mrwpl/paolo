import Negativity.ProjectiveChartTranscendence

/-! Dominance of the glued map attached to a nonglobal rational function. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

private local instance {k : Type u} [Field k] : GradedAlgebra (standardGrading k) :=
  MvPolynomial.gradedAlgebra

private theorem Xzero_mem_one {k : Type u} [Field k] :
    (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) k) ∈
      standardGrading k 1 := by
  rw [standardGrading, MvPolynomial.homogeneousSubmodule_one_eq_span_X]
  exact Submodule.subset_span ⟨0, rfl⟩

/-- A dominant map between integral schemes sends generic point to generic point. -/
theorem map_genericPoint_of_isDominant {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsDominant f] :
    f.base (genericPoint X) = genericPoint Y := by
  apply ((genericPoint_spec Y).eq _).symm
  have h := (genericPoint_spec X).image f.continuous
  have hclosure : closure (f '' Set.univ) = Set.univ := by
    simpa only [Set.image_univ] using f.denseRange.closure_range
  simpa only [hclosure] using h

/-- Injectivity on the affine coordinate ring makes the affine piece of
the rational projective map dominant. -/
theorem rationalFirstChart_isDominant
    {k : Type u} [Field k] (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (sC : C ⟶ Spec (.of k))
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (h : C.functionField)
    (hnot : ¬ (letI : Nonempty (⊤ : C.Opens) :=
      ⟨⟨genericPoint C, trivial⟩⟩
      ∃ a : Γ(C, ⊤), C.germToFunctionField ⊤ a = h)) :
    IsDominant (firstOverlapAffineMap (rationalRegularLocus C h).toScheme
      (baseRingHomOnOpen sC (rationalRegularLocus C h))
      ((rationalRegularLocus C h).topIso.inv
        (rationalRegularSection C h))) := by
  let U := rationalRegularLocus C h
  let a := U.topIso.inv (rationalRegularSection C h)
  let φ := baseRingHomOnOpen sC U
  let ev := awayCoordinateEval (chartCoordinateMap U.toScheme φ a) 1 (by simp)
  have hev : Function.Injective ev :=
    rationalFirstChart_eval_injective C sC hnormal h hnot
  haveI : NoetherianSpace U.toScheme :=
    U.ι.isOpenEmbedding.isInducing.noetherianSpace
  haveI : CompactSpace U.toScheme := inferInstance
  haveI : IsDominant U.toScheme.toSpecΓ := inferInstance
  have hspec : IsDominant (Spec.map (CommRingCat.ofHom ev)) := by
    rw [isDominant_iff]
    change DenseRange (PrimeSpectrum.comap ev)
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical ev).mpr
    rw [(RingHom.injective_iff_ker_eq_bot ev).mp hev]
    exact bot_le
  letI : IsIntegral (projectiveLine k) := projectiveLine_isIntegral k
  let W := Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)
  have hW : (W : Set (projectiveLine k)).Nonempty := by
    exact ⟨projectiveLineGenericPoint k,
      projectiveLineGenericPoint_mem_basicOpen k _ (by simp)⟩
  have hι : IsDominant W.ι := Opens.isDominant_ι (W.isOpen.dense hW)
  letI : IsDominant W.ι := hι
  have haway : IsDominant
      (Proj.awayι (standardGrading k) (MvPolynomial.X 0)
        Xzero_mem_one (by decide)) := by
    change IsDominant
      ((Proj.basicOpenIsoSpec (standardGrading k) (MvPolynomial.X 0)
        Xzero_mem_one (by decide)).inv ≫ W.ι)
    infer_instance
  change IsDominant (U.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ev) ≫
    Proj.awayι (standardGrading k) (MvPolynomial.X 0)
      Xzero_mem_one (by decide))
  letI : IsDominant (Spec.map (CommRingCat.ofHom ev)) := hspec
  letI : IsDominant (Proj.awayι (standardGrading k)
    (MvPolynomial.X 0) Xzero_mem_one (by decide)) := haway
  have hcomp : IsDominant (U.toScheme.toSpecΓ ≫
      Spec.map (CommRingCat.ofHom ev)) := by
    exact ⟨(Spec.map (CommRingCat.ofHom ev)).denseRange.comp
      U.toScheme.toSpecΓ.denseRange (Spec.map (CommRingCat.ofHom ev)).continuous⟩
  letI : IsDominant (U.toScheme.toSpecΓ ≫
      Spec.map (CommRingCat.ofHom ev)) := hcomp
  let g := Proj.awayι (standardGrading k) (MvPolynomial.X 0)
    Xzero_mem_one (by decide)
  have hg : IsDominant g := haway
  exact ⟨hg.denseRange.comp hcomp.denseRange g.continuous⟩

/-- The glued projective map associated to a nonglobal rational function
is dominant. -/
theorem rationalFunctionProjectiveMap_isDominant_of_nonglobal
    {k : Type u} [Field k] (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1)
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (sC : C ⟶ Spec (.of k)) (h : C.functionField) (hh : h ≠ 0)
    (hnot : ¬ (letI : Nonempty (⊤ : C.Opens) :=
      ⟨⟨genericPoint C, trivial⟩⟩
      ∃ a : Γ(C, ⊤), C.germToFunctionField ⊤ a = h)) :
    IsDominant (rationalFunctionProjectiveMap C hC hnormal sC h hh) := by
  let U := rationalRegularLocus C h
  have hfirst := rationalFirstChart_isDominant C sC hnormal h hnot
  have hrestrict := rationalFunctionProjectiveMap_restrict_first
    C hC hnormal sC h hh
  haveI : IsDominant (U.ι ≫
      rationalFunctionProjectiveMap C hC hnormal sC h hh) :=
    hrestrict ▸ hfirst
  exact IsDominant.of_comp U.ι _

/-- A nonglobal rational function on a proper normal integral curve gives
an actual finite morphism to `P¹`, with no dominance hypothesis left. -/
theorem rationalFunctionProjectiveMap_isFinite_of_nonglobal
    {k : Type u} [Field k] (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1)
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (h : C.functionField) (hh : h ≠ 0)
    (hnot : ¬ (letI : Nonempty (⊤ : C.Opens) :=
      ⟨⟨genericPoint C, trivial⟩⟩
      ∃ a : Γ(C, ⊤), C.germToFunctionField ⊤ a = h)) :
    IsFinite (rationalFunctionProjectiveMap C hC hnormal sC h hh) := by
  letI : IsIntegral (projectiveLine k) := projectiveLine_isIntegral k
  letI : IsDominant (rationalFunctionProjectiveMap C hC hnormal sC h hh) :=
    rationalFunctionProjectiveMap_isDominant_of_nonglobal C hC hnormal sC h hh hnot
  apply rationalFunctionProjectiveMap_isFinite_of_dominant C hC hnormal sC h hh
  exact map_genericPoint_of_isDominant _

/-- The resulting finite map is flat, including at both zero and pole
fibers of the rational function. -/
theorem rationalFunctionProjectiveMap_flat_of_nonglobal
    {k : Type u} [Field k] (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1)
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (h : C.functionField) (hh : h ≠ 0)
    (hnot : ¬ (letI : Nonempty (⊤ : C.Opens) :=
      ⟨⟨genericPoint C, trivial⟩⟩
      ∃ a : Γ(C, ⊤), C.germToFunctionField ⊤ a = h)) :
    Flat (rationalFunctionProjectiveMap C hC hnormal sC h hh) := by
  letI : IsIntegral (projectiveLine k) := projectiveLine_isIntegral k
  letI : IsFinite (rationalFunctionProjectiveMap C hC hnormal sC h hh) :=
    rationalFunctionProjectiveMap_isFinite_of_nonglobal C hC hnormal sC h hh hnot
  letI : IsDominant (rationalFunctionProjectiveMap C hC hnormal sC h hh) :=
    rationalFunctionProjectiveMap_isDominant_of_nonglobal C hC hnormal sC h hh hnot
  exact finiteDominant_projectiveLine_flat _ (map_genericPoint_of_isDominant _)

/-- The actual finite flat map from a nonglobal rational function has one
geometric rank throughout the projective line. -/
theorem rationalFunctionProjectiveMap_finrank_const_of_nonglobal
    {k : Type u} [Field k] (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1)
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (h : C.functionField) (hh : h ≠ 0)
    (hnot : ¬ (letI : Nonempty (⊤ : C.Opens) :=
      ⟨⟨genericPoint C, trivial⟩⟩
      ∃ a : Γ(C, ⊤), C.germToFunctionField ⊤ a = h))
    (x y : projectiveLine k) :
    (rationalFunctionProjectiveMap C hC hnormal sC h hh).finrank x =
      (rationalFunctionProjectiveMap C hC hnormal sC h hh).finrank y := by
  letI : IsIntegral (projectiveLine k) := projectiveLine_isIntegral k
  letI : IsFinite (rationalFunctionProjectiveMap C hC hnormal sC h hh) :=
    rationalFunctionProjectiveMap_isFinite_of_nonglobal C hC hnormal sC h hh hnot
  letI : IsDominant (rationalFunctionProjectiveMap C hC hnormal sC h hh) :=
    rationalFunctionProjectiveMap_isDominant_of_nonglobal C hC hnormal sC h hh hnot
  exact finiteDominant_projectiveLine_finrank_const _
    (map_genericPoint_of_isDominant _) x y

end Negativity
