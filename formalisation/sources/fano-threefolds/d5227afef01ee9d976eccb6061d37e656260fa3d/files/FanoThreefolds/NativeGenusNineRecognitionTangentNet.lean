import FanoThreefolds.NativeGenusNineRecognitionDegreeRigidity
import FanoThreefolds.NativeGenusBoundQuadricComponent
import FanoThreefolds.NativeGenusBoundImageDegree

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open ProjectiveSpectrum.Proj (twistingSheaf)

universe u
namespace FanoThreefolds.PanelE.GenusNineRecognition.Slice
open LowGenus GenusBound.Projection GenusBound.Point
open PanelG.RegularCut

attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] cutBaseInvertible cutTwistInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

variable {k : Type u} [Field k] {X Y Z : Scheme.{u}} {N m : ℕ}

/-- A minimal homogeneous prime suffices for the comparison with components,
including for a subsystem of the equations of the image. -/
theorem component_of_minimal [IsIntegral X]
    (i : X ⟶ Space k N) [IsClosedImmersion i]
    (F : Fin m → polyGrading k N 2)
    (min : (i (genericPoint X)).asHomogeneousIdeal.toIdeal ∈
      (Ideal.span (Set.range fun a => (F a).val)).minimalPrimes)
    (f : Z ⟶ Space k N) [IsClosedImmersion f] [IsIntegral Z]
    (eqs : ∀ a, equationIdeal (F a) ≤ f.ker) (inc : f.ker ≤ i.ker) :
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
  have lower : η.asHomogeneousIdeal.toIdeal ≤ ζ.asHomogeneousIdeal.toIdeal := by
    refine min.2 ?_ le
    refine ⟨ζ.isPrime,Ideal.span_le.mpr ?_⟩
    rintro _ ⟨r,rfl⟩
    exact mem_imagePrime_of_equation f 2 (F r) (eqs r) (genericPoint Z)
  exact le_antisymm inc (le_ker_of_generic f i.ker
    (i.range_subset_ker_support (in_image_of_prime_le i ζ lower)))

theorem linear_injection_image
    (j : X ⟶ Space k N) [IsProper j]
    (lin : Function.Injective (pullbackSectionTop j (twistingSheaf (polyGrading k N) 1))) :
    Function.Injective (pullbackSectionTop j.imageι (twistingSheaf (polyGrading k N) 1)) := by
  let i := j.imageι
  let T := twistingSheaf (polyGrading k N) 1
  have full : Function.Injective (pullbackSectionTop (j.toImage ≫ i) T) := by
    rw [show j.toImage ≫ i = j from j.toImage_imageι]
    exact lin
  intro a b h
  apply full
  apply Scheme.Modules.inv_app_injective ((Scheme.Modules.pullbackComp j.toImage i).app T) (op ⊤)
  have middle := congrArg (pullbackSectionTop j.toImage ((Scheme.Modules.pullback i).obj T)) h
  exact (pullbackSectionTop_comp j.toImage i T a).trans
    (middle.trans (pullbackSectionTop_comp j.toImage i T b).symm)

variable [IsAlgClosed k] [CharZero k]

set_option maxHeartbeats 520000 in
/-- Any net of quadrics through the nondegenerate image without two-product
equations cuts it out at the generic point, up to radical. -/
theorem net_minimal [IsIntegral X]
    (j : X ⟶ Space k 6) [IsClosedImmersion j] (dim : topologicalKrullDim X = 3)
    (nd : Function.Injective (pullbackSectionTop j (twistingSheaf (polyGrading k 6) 1)))
    (no : GenusBound.Point.NoTwoProducts j)
    (F : Fin 3 → polyGrading k 6 2) (ind : LinearIndependent k F)
    (each : ∀ a, equationIdeal (F a) ≤ j.ker) :
    (j (genericPoint X)).asHomogeneousIdeal.toIdeal ∈
      (Ideal.span (Set.range fun a => (F a).val)).minimalPrimes := by
  let η := j (genericPoint X)
  let P := η.asHomogeneousIdeal.toIdeal
  refine ⟨⟨η.isPrime,Ideal.span_le.mpr ?_⟩,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact mem_imagePrime_of_equation j 2 (F i) (each i) (genericPoint X)
  · intro Q hQ le
    by_contra nle
    let H := Q.homogeneousCore (polyGrading k 6)
    letI : H.toIdeal.IsPrime := hQ.1.homogeneousCore
    have lt : H.toIdeal < P :=
      lt_of_le_of_lt (Ideal.toIdeal_homogeneousCore_le _ _) (lt_of_le_not_ge le nle)
    have ht := proper_subprime_height (n := 0) j dim nd H.toIdeal lt
    have low (a) (ha : a ∈ H.toIdeal) := lowDegree_zero_of_mem_genericPrime j nd a (lt.le ha)
    have mem (i : Fin 3) : (F i).val ∈ H.toIdeal :=
      Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨2,(F i).property⟩
        (hQ.2 (Ideal.subset_span (Set.mem_range_self i)))
    obtain ⟨G,nz,van,split⟩ := cone_estimate k 1 0 (by decide) H.toIdeal
      H.isHomogeneous ht low F ind mem
    exact no G (fun h => nz (Subtype.ext h)) (equation_of_generic j 2 G (lt.le van)) split

set_option maxHeartbeats 560000 in
/-- The Bézout equality for this net is scheme-theoretic. -/
theorem net_ideal [IsIntegral X]
    (j : X ⟶ Space k 6) [IsClosedImmersion j] (dim : topologicalKrullDim X = 3)
    (degree : power j 3 dim.le = 8)
    (nd : Function.Injective (pullbackSectionTop j (twistingSheaf (polyGrading k 6) 1)))
    (no : GenusBound.Point.NoTwoProducts j)
    (F : Fin 3 → polyGrading k 6 2) (ind : LinearIndependent k F)
    (each : ∀ a, equationIdeal (F a) ≤ j.ker) :
    (⨆ a, equationIdeal (F a)) = j.ker := by
  let P := Space k 6
  letI : IsIntegral P := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 6
  letI : SmoothOfRelativeDimension 6 (projToSpecCoeff k 6) :=
    Stacks.AlgebraicGeometry.ProjPolyChart.smoothOfRelativeDimension_projToSpecCoeff k 6
  have ambient := polynomialProj_dimension k 6
  have one : power (𝟙 P) 6 ambient.le = 1 := polynomialProj_hyperplaneDegree k 6
  have cm : IsCohenMacaulay P :=
    isCohenMacaulay_of_isRegular (isRegular_of_smooth_over_field (projToSpecCoeff k 6))
  have simpCut : sumCut (Scheme.Hom.ker (𝟙 P)) F = ⨆ a, equationIdeal (F a) := by
    rw [sumCut,Scheme.Hom.ker_eq_bot_of_isIso,bot_sup_eq]
  have comp : Component j (sumCut (Scheme.Hom.ker (𝟙 P)) F) := by
    rw [simpCut]
    refine ⟨iSup_le each,?_⟩
    intro Z g _ _ inc sub
    exact component_of_minimal j F (net_minimal j dim nd no F ind each) g
      (fun a => (le_iSup (fun t => equationIdeal (F t)) a).trans inc) sub
  rw [← simpCut]
  exact (rigidity j dim 2 (by decide) 3 (𝟙 P) ambient (by decide) F comp).2.2 cm
    (by rw [degree,one]; decide)

theorem birational_power [IsIntegral X]
    (s : X ⟶ Spec (.of k)) [IsProper s] (dx : topologicalKrullDim X = 3)
    (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M]
    {d : ℤ} (vol : selfIntersectionNumber k s (𝟙 X) 3 dx.le M = d) (nz : d ≠ 0)
    (j : X ⟶ Space k N) [IsProper j] (tri : j ≫ projToSpecCoeff k N = s)
    (pol : cutTwist j 1 ≅ M)
    (dy : topologicalKrullDim j.image = 3) (bir : IsBirational j.toImage) :
    power j.imageι 3 dy.le = d := by
  letI : IsIntegral j.image := Stacks.Chow.isIntegral_image j
  letI hj : IsProper j.toImage := Stacks.Chow.isProper_toImage j
  letI : LocallyOfFiniteType j.toImage := hj.toLocallyOfFiniteType
  obtain ⟨_,product⟩ := map_degree s dx M vol nz j tri pol
  have one : degreeOver j.toImage = 1 := (degree_one_iff_isBirational j.toImage).mpr bir
  rw [one,Nat.cast_one,one_mul] at product
  exact (intersectionNumber_restricted_source (projToSpecCoeff k N) j.imageι 3 dy.le
    (fun _ => twistingSheaf (polyGrading k N) 1)).trans product

set_option maxHeartbeats 550000 in
/-- The original proper map has exactly the ideal of the net. This equality
includes the embedded and nonreduced structure of the complete intersection. -/
theorem tangent_ideal [IsIntegral X]
    (j : X ⟶ Space k 6) [IsProper j]
    (dy : topologicalKrullDim j.image = 3)
    (deg : power j.imageι 3 dy.le = 8)
    (lin : Function.Injective (pullbackSectionTop j (twistingSheaf (polyGrading k 6) 1)))
    (no : GenusBound.Point.NoTwoProducts j)
    (F : Fin 3 → polyGrading k 6 2) (ind : LinearIndependent k F)
    (each : ∀ a, equationIdeal (F a) ≤ j.ker) :
    (⨆ a, equationIdeal (F a)) = j.ker := by
  letI : IsIntegral j.image := Stacks.Chow.isIntegral_image j
  have ker : j.imageι.ker = j.ker := j.ker.ker_subschemeι
  have no' : GenusBound.Point.NoTwoProducts j.imageι :=
    fun Q nz eq => no Q nz (eq.trans_eq ker)
  exact (net_ideal j.imageι dy deg (linear_injection_image j lin) no' F ind
    (fun a => (each a).trans_eq ker.symm)).trans ker

end FanoThreefolds.PanelE.GenusNineRecognition.Slice
