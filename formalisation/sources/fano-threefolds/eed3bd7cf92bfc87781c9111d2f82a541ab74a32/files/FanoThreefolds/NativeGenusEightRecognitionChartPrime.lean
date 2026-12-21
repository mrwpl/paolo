import FanoThreefolds.NativeGenusBoundLineCharts
import FanoThreefolds.NativeGenusBoundChartProducts
import FanoThreefolds.NativeGenusBoundSubsystemMap

open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial Opposite
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u
namespace FanoThreefolds.PanelE.GenusEightRecognition
open GenusBound GenusBound.Projection GenusBound.GenericLine
open PointProjAtlas

attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {n : ℕ} {Y : Scheme.{u}}
    (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k n)) (j : Fin (n+1))

/-- Vanishing of a homogeneous equation on one nonempty affine chart of an
proper integral source detects vanishing on the entire scheme. -/
theorem equation_on_chart [IsProper i] [IsIntegral Y]
    [Nonempty (subschemeChart i j)] {d : ℕ} (F : polyGrading k n d) :
    PanelG.RegularCut.equationIdeal F ≤ i.ker ↔ chartPresentation i j (dehomCoeff k j F.val) = 0 := by
  let P := AlgebraicGeometry.Proj (polyGrading k n)
  let U : P.affineOpens := ⟨Proj.basicOpen (polyGrading k n) (X j),isAffineOpen_basicOpen_X (R := k) j⟩
  let I := PanelG.RegularCut.equationIdeal F
  let f := sectionsChartEquiv k j (dehomCoeff k j F.val)
  have localEq : I.ideal U = Ideal.span {f} := by
    rw [← I.ker_subschemeι,Scheme.Hom.ker_apply]
    exact ker_app_basicOpen_X_of_ker_eq_zeroScheme k F I.subschemeι I.ker_subschemeι j
  have localKer : i.ker.ideal U = RingHom.ker (i.app U.1).hom := Scheme.Hom.ker_apply i U
  constructor
  · intro inc
    exact (show f ∈ RingHom.ker (i.app U.1).hom from localKer ▸
      (Scheme.IdealSheafData.le_def.mp inc U) (localEq ▸ Ideal.mem_span_singleton_self f))
  · intro zero
    have incl : I.ideal U ≤ i.ker.ideal U := by
      rw [localEq,localKer]
      exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr zero)
    let UY := subschemeChart i j
    let witness : subschemeChart i j := Classical.choice ‹Nonempty (subschemeChart i j)›
    have inside : i (genericPoint Y) ∈ U.1 := (genericPoint_specializes witness.val).mem_open UY.isOpen witness.property
    have hη : i (genericPoint Y) ∈ I.support := by
      apply (Scheme.IdealSheafData.mem_supportSet_iff_of_mem (I := I) (U := U) inside).mpr
      have kerhit := (Scheme.IdealSheafData.mem_supportSet_iff_of_mem (I := i.ker) (U := U) inside).mp
        (i.range_subset_ker_support ⟨genericPoint Y,rfl⟩)
      rw [Scheme.mem_zeroLocus_iff] at kerhit ⊢
      exact fun a ha => kerhit a (incl ha)
    have support : Set.range i ⊆ (I.support : Set P) := by
      rintro _ ⟨y,rfl⟩
      exact ((genericPoint_specializes y).map i.continuous).mem_closed I.support.isClosed hη
    refine (Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mp (Closeds.closure_le.mpr support)).trans ?_
    simpa only [Scheme.IdealSheafData.vanishingIdeal_top,Scheme.nilradical_eq_bot,
      Scheme.IdealSheafData.map_bot,Closeds.coe_top,Set.image_univ] using
      (Scheme.IdealSheafData.map_vanishingIdeal i (⊤ : Closeds Y)).symm.le


private theorem restrict_coeff {A B : CommRingCat.{u}}
    (f : CommRingCat.of k ⟶ A) (r : A ⟶ B) (g : CommRingCat.of k ⟶ B)
    (h : f ≫ r = g) (x : k) : r.hom (f.hom x) = g.hom x := by
  subst g
  rfl

set_option maxHeartbeats 1500000 in
/-- The original homogeneous prime is detected on any smaller nonempty
open. This permits simultaneous evaluation of two different linear systems. -/
theorem chart_prime [IsProper i] [IsIntegral Y] [Nonempty (subschemeChart i j)]
    (U : Y.Opens) [Nonempty U] (incl : U ≤ subschemeChart i j) :
    letI := (openCoeffHom (i ≫ projToSpecCoeff k n) U).hom.toAlgebra
    ∃ e : MvPolynomial (Fin (n+1)) k →ₐ[k] Γ(Y,U),
      (∀ a, e a = (Y.presheaf.map (homOfLE incl).op).hom (normalized i j a)) ∧
      ∀ d (F : polyGrading k n d), e F.val = 0 ↔
        F.val ∈ (i (genericPoint Y)).asHomogeneousIdeal := by
  let s := i ≫ projToSpecCoeff k n
  let W := subschemeChart i j
  letI := (openCoeffHom s U).hom.toAlgebra
  let r := Y.presheaf.map (homOfLE incl).op
  have tri : openCoeffHom s W ≫ r = openCoeffHom s U := by
    let base := (Scheme.ΓSpecIso (CommRingCat.of k)).inv
    have cmp : s.appLE ⊤ W le_top ≫ r = s.appLE ⊤ U le_top := s.appLE_map le_top (homOfLE incl).op
    change (base ≫ s.appLE ⊤ W le_top) ≫ r = base ≫ s.appLE ⊤ U le_top
    exact (Category.assoc _ _ _).trans
      (congrArg (fun b : Γ(Spec (CommRingCat.of k),⊤) ⟶ Γ(Y,U) => base ≫ b) cmp)
  let e : MvPolynomial (Fin (n+1)) k →ₐ[k] Γ(Y,U) :=
    { r.hom.comp (normalized i j) with
      commutes' := fun c => by
        change r.hom (normalized i j (C c)) = (openCoeffHom s U).hom c
        exact (congrArg r.hom (normalized_C i j c)).trans
          (restrict_coeff (openCoeffHom s W) r (openCoeffHom s U) tri c) }
  have value (a) : e a = r.hom (normalized i j a) := rfl
  refine ⟨e,value,?_⟩
  intro d
  rw [← Nat.mul_one d]
  intro F
  have key : e F.val = 0 ↔ normalized i j F.val = 0 :=
    by
      rw [value]
      exact ⟨fun h => map_injective_of_isIntegral Y (homOfLE incl) (h.trans (map_zero r.hom).symm),
        fun h => (congrArg r.hom h).trans (map_zero r.hom)⟩
  refine key.trans ?_
  have eq := equation_on_chart i j F
  exact ⟨fun h => LowGenus.mem_imagePrime_of_equation i d F (eq.mpr h) (genericPoint Y),
    fun h => eq.mp (equation_of_generic i _ F h)⟩

end FanoThreefolds.PanelE.GenusEightRecognition
