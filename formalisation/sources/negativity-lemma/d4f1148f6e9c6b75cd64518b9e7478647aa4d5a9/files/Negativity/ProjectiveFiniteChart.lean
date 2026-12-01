import Negativity.ProjectiveMapOverBase
import Negativity.FiniteFlatCurveFiber
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-! Scheme-theoretic affine preimages of the two target charts under a
finite morphism to the actual projective line. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

private local instance {k : Type u} [Field k] : GradedAlgebra (standardGrading k) :=
  MvPolynomial.gradedAlgebra

private local instance (k : Type u) [Field k] : IsIntegral (projectiveLine k) :=
  projectiveLine_isIntegral k

private theorem X_mem_one {k : Type u} [Field k] (i : Fin 2) :
    (MvPolynomial.X i : MvPolynomial (Fin 2) k) ∈ standardGrading k 1 := by
  rw [standardGrading, MvPolynomial.homogeneousSubmodule_one_eq_span_X]
  exact Submodule.subset_span ⟨i, rfl⟩

/-- The inverse image of either standard affine chart under a finite map is
affine. The source may be singular. -/
theorem finiteMap_projectiveChart_preimage_affine {k : Type u} [Field k]
    {C : Scheme.{u}} (f : C ⟶ projectiveLine k) [IsFinite f] (i : Fin 2) :
    IsAffineOpen (f ⁻¹ᵁ Proj.basicOpen (standardGrading k) (MvPolynomial.X i)) := by
  exact (Proj.isAffineOpen_basicOpen (standardGrading k) (MvPolynomial.X i)
    (X_mem_one i) (by decide)).preimage f

/-- The map on global section rings of either affine chart is finite. This
is the actual ring map to which the PID weighted-fiber theorem must be
transferred. -/
theorem finiteMap_projectiveChart_ring_finite {k : Type u} [Field k]
    {C : Scheme.{u}} (f : C ⟶ projectiveLine k) [IsFinite f] (i : Fin 2) :
    (f.app (Proj.basicOpen (standardGrading k) (MvPolynomial.X i))).hom.Finite :=
  f.finite_app _ (Proj.isAffineOpen_basicOpen (standardGrading k)
    (MvPolynomial.X i) (X_mem_one i) (by decide))

/-- The global section ring of the first standard open of the actual Proj
line is the polynomial ring, including the restriction-to-chart isomorphism. -/
def firstProjectiveChartSectionRingEquiv (k : Type u) [Field k] :
    Γ(projectiveLine k, Proj.basicOpen (standardGrading k) (MvPolynomial.X 0))
      ≃+* Polynomial k := by
  let U := Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)
  let e := Proj.basicOpenIsoSpec (standardGrading k) (MvPolynomial.X 0)
    (X_mem_one (k := k) 0) (by decide)
  letI : IsIso e.inv := Iso.isIso_inv e
  letI : IsIso e.inv.appTop := inferInstanceAs (IsIso (e.inv.app ⊤))
  exact (U.topIso.symm ≪≫ asIso e.inv.appTop ≪≫
    (Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away
      (standardGrading k) (MvPolynomial.X 0))))).commRingCatIsoToRingEquiv.trans
      (firstProjectiveCoordinateRingEquiv k)

def secondProjectiveChartSectionRingEquiv (k : Type u) [Field k] :
    Γ(projectiveLine k, Proj.basicOpen (standardGrading k) (MvPolynomial.X 1))
      ≃+* Polynomial k := by
  let U := Proj.basicOpen (standardGrading k) (MvPolynomial.X 1)
  let e := Proj.basicOpenIsoSpec (standardGrading k) (MvPolynomial.X 1)
    (X_mem_one (k := k) 1) (by decide)
  letI : IsIso e.inv := Iso.isIso_inv e
  letI : IsIso e.inv.appTop := inferInstanceAs (IsIso (e.inv.app ⊤))
  exact (U.topIso.symm ≪≫ asIso e.inv.appTop ≪≫
    (Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away
      (standardGrading k) (MvPolynomial.X 1))))).commRingCatIsoToRingEquiv.trans
      (secondProjectiveCoordinateRingEquiv k)

theorem firstProjectiveChartSectionRing_isPID (k : Type u) [Field k] :
    IsPrincipalIdealRing
      Γ(projectiveLine k, Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)) :=
  IsPrincipalIdealRing.of_surjective
    (firstProjectiveChartSectionRingEquiv k).symm.toRingHom
    (firstProjectiveChartSectionRingEquiv k).symm.surjective

theorem secondProjectiveChartSectionRing_isPID (k : Type u) [Field k] :
    IsPrincipalIdealRing
      Γ(projectiveLine k, Proj.basicOpen (standardGrading k) (MvPolynomial.X 1)) :=
  IsPrincipalIdealRing.of_surjective
    (secondProjectiveChartSectionRingEquiv k).symm.toRingHom
    (secondProjectiveChartSectionRingEquiv k).symm.surjective

theorem projectiveChartSectionRing_isPID (k : Type u) [Field k] (i : Fin 2) :
    IsPrincipalIdealRing
      Γ(projectiveLine k, Proj.basicOpen (standardGrading k) (MvPolynomial.X i)) := by
  fin_cases i
  · exact firstProjectiveChartSectionRing_isPID k
  · exact secondProjectiveChartSectionRing_isPID k

theorem projectiveChartSectionRing_isDomain (k : Type u) [Field k] (i : Fin 2) :
    IsDomain
      Γ(projectiveLine k, Proj.basicOpen (standardGrading k) (MvPolynomial.X i)) := by
  fin_cases i
  · exact Function.Injective.isDomain
      (firstProjectiveChartSectionRingEquiv k).toRingHom
      (firstProjectiveChartSectionRingEquiv k).injective
  · exact Function.Injective.isDomain
      (secondProjectiveChartSectionRingEquiv k).toRingHom
      (secondProjectiveChartSectionRingEquiv k).injective

theorem isDominant_of_map_genericPoint {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y)
    (hmap : f.base (genericPoint X) = genericPoint Y) : IsDominant f := by
  refine ⟨?_⟩
  rw [DenseRange, dense_iff_closure_eq]
  apply Set.eq_univ_of_univ_subset
  rw [← genericPoint_closure]
  apply closure_mono
  intro y hy
  simp only [Set.mem_singleton_iff] at hy
  exact ⟨genericPoint X, by simpa [hy] using hmap⟩

theorem finiteDominant_projectiveChart_app_injective
    {k : Type u} [Field k] {C : Scheme.{u}} [IsIntegral C]
    (f : C ⟶ projectiveLine k) [IsFinite f]
    (hmap : f.base (genericPoint C) = genericPoint (projectiveLine k))
    (i : Fin 2) :
    Function.Injective
      (f.app (Proj.basicOpen (standardGrading k) (MvPolynomial.X i))).hom := by
  letI : IsDominant f := isDominant_of_map_genericPoint f hmap
  letI : IsReduced (projectiveLine k) := projectiveLine_isReduced
  letI : IsSchemeTheoreticallyDominant f :=
    IsSchemeTheoreticallyDominant.of_isDominant f
  exact f.app_injective _

/-- A finite dominant map to the projective line has a flat ring map on
each standard affine chart, by torsion-freeness over its PID coordinate ring. -/
theorem finiteDominant_projectiveChart_flat_app
    {k : Type u} [Field k] {C : Scheme.{u}} [IsIntegral C]
    (f : C ⟶ projectiveLine k) [IsFinite f]
    (hmap : f.base (genericPoint C) = genericPoint (projectiveLine k))
    (i : Fin 2) :
    (f.app (Proj.basicOpen (standardGrading k) (MvPolynomial.X i))).hom.Flat := by
  let U := Proj.basicOpen (standardGrading k) (MvPolynomial.X i)
  let R := Γ(projectiveLine k, U)
  let S := Γ(C, f ⁻¹ᵁ U)
  have hU : Nonempty U := by
    refine ⟨⟨projectiveLineGenericPoint k, ?_⟩⟩
    exact projectiveLineGenericPoint_mem_basicOpen k _ (by simp)
  have hgeneric : genericPoint (projectiveLine k) ∈ U :=
    ((genericPoint_spec (projectiveLine k)).mem_open_set_iff U.isOpen).mpr
      (by simpa using hU)
  letI : Nonempty (f ⁻¹ᵁ U) :=
    ⟨⟨genericPoint C, by simpa [hmap] using hgeneric⟩⟩
  letI : IsPrincipalIdealRing R := projectiveChartSectionRing_isPID k i
  letI : IsDomain R := projectiveChartSectionRing_isDomain k i
  letI : IsDomain S := IsIntegral.component_integral (f ⁻¹ᵁ U)
  letI : Algebra R S := (f.app U).hom.toAlgebra
  have hflat : Module.Flat R S :=
    finiteDomainAlgebra_flat_of_pid R S
      (finiteDominant_projectiveChart_app_injective f hmap i)
  exact hflat

/-- The abstract PID weighted-fiber formula instantiated on one actual
projective target chart. The injectivity condition is the remaining
dominance-to-ring-map bridge. -/
theorem finiteMap_projectiveChart_weighted_fiber_length
    {k : Type u} [Field k] {C : Scheme.{u}} [IsIntegral C]
    (f : C ⟶ projectiveLine k) [IsFinite f] (i : Fin 2)
    (hmap : f.base (genericPoint C) = genericPoint (projectiveLine k))
    (p : Ideal Γ(projectiveLine k,
      Proj.basicOpen (standardGrading k) (MvPolynomial.X i))) [p.IsPrime] :
    let U := Proj.basicOpen (standardGrading k) (MvPolynomial.X i)
    let R := Γ(projectiveLine k, U)
    let S := Γ(C, f ⁻¹ᵁ U)
    letI : Algebra R S := (f.app U).hom.toAlgebra
    letI : Module.Finite R S := f.finite_app U
      (Proj.isAffineOpen_basicOpen (standardGrading k) (MvPolynomial.X i)
        (X_mem_one i) (by decide))
    letI : Fintype (p.primesOver S) :=
      (Algebra.QuasiFinite.finite_primesOver (S := S) p).fintype
    (∑ q : p.primesOver S,
      (Module.length (Localization.AtPrime q.1)
        (Localization.AtPrime q.1 ⧸
          p.map (algebraMap R (Localization.AtPrime q.1)))).toNat *
        q.1.inertiaDeg R) = Module.finrank R S := by
  let U := Proj.basicOpen (standardGrading k) (MvPolynomial.X i)
  let R := Γ(projectiveLine k, U)
  let S := Γ(C, f ⁻¹ᵁ U)
  have hU : Nonempty U := by
    refine ⟨⟨projectiveLineGenericPoint k, ?_⟩⟩
    exact projectiveLineGenericPoint_mem_basicOpen k _ (by simp)
  have hgeneric : genericPoint (projectiveLine k) ∈ U :=
    ((genericPoint_spec (projectiveLine k)).mem_open_set_iff U.isOpen).mpr
      (by simpa using hU)
  letI : Nonempty (f ⁻¹ᵁ U) :=
    ⟨⟨genericPoint C, by simpa [hmap] using hgeneric⟩⟩
  letI : IsPrincipalIdealRing R := projectiveChartSectionRing_isPID k i
  letI : IsDomain R := projectiveChartSectionRing_isDomain k i
  letI : IsDomain S := IsIntegral.component_integral (f ⁻¹ᵁ U)
  letI : Algebra R S := (f.app U).hom.toAlgebra
  letI : Module.Finite R S := f.finite_app U
    (Proj.isAffineOpen_basicOpen (standardGrading k) (MvPolynomial.X i)
      (X_mem_one i) (by decide))
  exact finiteDomainAlgebra_weighted_quotient_length R S
    (finiteDominant_projectiveChart_app_injective f hmap i) p

end Negativity
