import FanoThreefolds.NativeGenusEightRecognitionPresentation

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

universe u
namespace FanoThreefolds.PanelE.GenusEightRecognition.Slice

open API20261208.GenusEight
open PanelB.LinearSection LowGenus GenusBound.Projection

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

variable {k : Type u} [Field k] {X Y Z : Scheme.{u}}

variable [IsAlgClosed k] [CharZero k] (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s]
    [Smooth s] (dim : topologicalKrullDim X = 3)

set_option maxHeartbeats 680000 in
/-- Any integral closed image through the original threefold on which
all fifteen independent quadrics vanish has the original image ideal. -/
theorem component_in_nine [IsIntegral X]
    (v : AtVolume s dim 14)
    (i : X ⟶ AlgebraicGeometry.Proj (polyGrading k 9)) [IsClosedImmersion i]
    (ci : CompletePolarization s i)
    (F : Fin 15 → polyGrading k 9 2) (ind : LinearIndependent k F)
    (van : ∀ a, PanelG.RegularCut.equationIdeal (F a) ≤ i.ker)
    (f : Z ⟶ AlgebraicGeometry.Proj (polyGrading k 9)) [IsClosedImmersion f] [IsIntegral Z]
    (eqs : ∀ a, PanelG.RegularCut.equationIdeal (F a) ≤ f.ker) (inc : f.ker ≤ i.ker) :
    f.ker = i.ker := by
  let a := IsClosedImmersion.lift f i inc
  have fac : a ≫ f = i := IsClosedImmersion.lift_fac f i inc
  let η := i (genericPoint X)
  let ζ := f (genericPoint Z)
  have spec : ζ ⤳ η := by
    have h := (genericPoint_specializes (a (genericPoint X))).map f.continuous
    change ζ ⤳ (a ≫ f) (genericPoint X) at h
    rw [fac] at h
    exact h
  have le : ζ.asHomogeneousIdeal.toIdeal ≤ η.asHomogeneousIdeal.toIdeal :=
    (ProjectiveSpectrum.le_iff_mem_closure _ ζ η).mpr spec.mem_closure
  have min := quadratic_minimal_prime s dim v i ci F ind van
  have lower : η.asHomogeneousIdeal.toIdeal ≤ ζ.asHomogeneousIdeal.toIdeal := by
    refine min.2 ?_ le
    refine ⟨ζ.isPrime,Ideal.span_le.mpr ?_⟩
    rintro _ ⟨r,rfl⟩
    exact mem_imagePrime_of_equation f 2 (F r) (eqs r) (genericPoint Z)
  have hit : ζ ∈ i.ker.support := i.range_subset_ker_support (in_image_of_prime_le i ζ lower)
  have support : Set.range f ⊆ (i.ker.support : Set _) := by
    rintro _ ⟨z,rfl⟩
    exact ((genericPoint_specializes z).map f.continuous).mem_closed i.ker.support.isClosed hit
  refine le_antisymm inc ?_
  refine (Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mp
    (Closeds.closure_le.mpr support)).trans ?_
  simpa only [Scheme.IdealSheafData.vanishingIdeal_top,Scheme.nilradical_eq_bot,
    Scheme.IdealSheafData.map_bot,Closeds.coe_top,Set.image_univ] using
    (Scheme.IdealSheafData.map_vanishingIdeal f (⊤ : Closeds Z)).symm.le

noncomputable def equations (b : Fin 15 → polyGrading k 9 1) (a : Fin 15) :
    polyGrading k 9 2 :=
  restrictForm b (API20261208.GenusEight.pluckerQuadrics k a)

/-- Transfer through the nine-plane as an actual closed immersion. -/
theorem component_in_ambient [IsIntegral X] (v : AtVolume s dim 14)
    (i : X ⟶ AlgebraicGeometry.Proj (polyGrading k 9)) [IsClosedImmersion i]
    (ci : CompletePolarization s i)
    (b : Fin 15 → polyGrading k 9 1) (hb : Submodule.span k (Set.range b) = ⊤)
    (ind : LinearIndependent k (equations b))
    (van : ∀ a, PanelG.RegularCut.equationIdeal (equations b a) ≤ i.ker)
    (h : Z ⟶ AlgebraicGeometry.Proj (polyGrading k 14)) [IsClosedImmersion h] [IsIntegral Z]
    (eqs : grassmannIdeal k ⊔ (embedding b hb).ker ≤ h.ker)
    (inc : h.ker ≤ (i ≫ embedding b hb).ker) :
    h.ker = (i ≫ embedding b hb).ker := by
  let e := embedding b hb
  have incl : e.ker ≤ h.ker := le_sup_right.trans eqs
  let f := IsClosedImmersion.lift e h incl
  have fac : f ≫ e = h := IsClosedImmersion.lift_fac e h incl
  letI : IsClosedImmersion (f ≫ e) := fac.symm ▸ (inferInstance : IsClosedImmersion h)
  letI : IsClosedImmersion f := IsClosedImmersion.of_comp_isClosedImmersion f e
  have eq : f.ker.map e = h.ker := by rw [← Scheme.Hom.ker_comp,fac]
  have sub : f.ker.map e ≤ i.ker.map e := by
    rw [eq,← Scheme.Hom.ker_comp]
    exact inc
  have small : f.ker ≤ i.ker := by
    simpa only [Scheme.IdealSheafData.comap_map_of_isClosedImmersion] using
      (Scheme.IdealSheafData.map_gc e).monotone_l sub
  have le : restrictedIdeal b ≤ f.ker := by
    rw [← grassmann_comap b hb]
    exact (Scheme.IdealSheafData.map_gc e).le_iff_le.mpr
      ((le_sup_left.trans eqs).trans_eq eq.symm)
  have rel := component_in_nine s dim v i ci (equations b) ind van f
    (fun a => (le_iSup (fun x => equationIdeal 9 2 (equations b x)) a).trans le) small
  change h.ker = (i ≫ e).ker
  rw [Scheme.Hom.ker_comp,← rel,eq]

end FanoThreefolds.PanelE.GenusEightRecognition.Slice
