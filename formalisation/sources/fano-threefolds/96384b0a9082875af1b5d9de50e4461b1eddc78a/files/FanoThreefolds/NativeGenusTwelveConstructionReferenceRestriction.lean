import FanoThreefolds.NativeGenusTwelveConstructionReferenceIntegral
import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.DegreeOneZeroLocus

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
universe u v
namespace FanoThreefolds.PanelE.GenusTwelve.Reference
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] {Z : Scheme.{u}} (j : Z ⟶ Plane k) [IsClosedImmersion j]
  (l : LinearForm k)

abbrev divisor := (rowIdeal l).comap j
abbrev cutMap := (divisor j l).subschemeι ≫ j

theorem cutMap_ker : (cutMap j l).ker = j.ker ⊔ rowIdeal l := by
  rw [cutMap, Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι,
    divisor, Stacks.IdealSheaf.map_comap_of_isClosedImmersion, sup_comm]

abbrev readForm (c : Column) :=
  chartPresentation j (position c) (dehomCoeff k (position c) l.val)

theorem cutMap_chart_ker (c : Column) :
    RingHom.ker (chartPresentation (cutMap j l) (position c)) =
      RingHom.ker (chartPresentation j (position c)) ⊔
        Ideal.span {dehomCoeff k (position c) l.val} := by
  let e := (sectionsChartEquiv k (position c)).toRingHom
  apply (Ideal.relIsoOfBijective e (sectionsChartEquiv k (position c)).bijective).symm.injective
  change (RingHom.ker (chartPresentation (cutMap j l) (position c))).map e = Ideal.map e
    (RingHom.ker (chartPresentation j (position c)) ⊔ Ideal.span {dehomCoeff k (position c) l.val})
  rw [Ideal.map_sup, kernel_on_pivot (cutMap j l) c, kernel_on_pivot j c,
    cutMap_ker, Scheme.IdealSheafData.ideal_sup, Pi.sup_apply, row_ideal_pivot,
    Ideal.map_span, Set.image_singleton] <;> rfl

/-- Restrict an actual chart to a further hyperplane, with the full principal
kernel and its values on ambient polynomials. -/
def restrict (c : Column) :
    Γ(Z,cell j c) →+* Γ((divisor j l).subscheme,cell (cutMap j l) c) :=
  (chartPresentation j (position c)).liftOfSurjective (chartPresentation_surjective _ _)
    ⟨chartPresentation (cutMap j l) (position c),by rw [cutMap_chart_ker]; exact le_sup_left⟩

theorem restrict_comp (c : Column) :
    (restrict j l c).comp (chartPresentation j (position c)) =
      chartPresentation (cutMap j l) (position c) :=
  RingHom.liftOfSurjective_comp (chartPresentation j (position c))
    (chartPresentation_surjective _ _)
    ⟨chartPresentation (cutMap j l) (position c),by rw [cutMap_chart_ker]; exact le_sup_left⟩

theorem restrict_surjective (c : Column) : Function.Surjective (restrict j l c) := by
  intro x
  obtain ⟨a,rfl⟩ := chartPresentation_surjective (cutMap j l) (position c) x
  exact ⟨_, DFunLike.congr_fun (restrict_comp j l c) a⟩

theorem restrict_kernel (c : Column) :
    RingHom.ker (restrict j l c) = Ideal.span {readForm j l c} := by
  rw [← Ideal.map_comap_of_surjective (chartPresentation j (position c))
    (chartPresentation_surjective _ _) (RingHom.ker (restrict j l c)),
    RingHom.comap_ker, restrict_comp, cutMap_chart_ker, Ideal.map_sup, RingHom.map_ker,
    bot_sup_eq, Ideal.map_span, Set.image_singleton]

theorem restrict_ratio (c a : Column) :
    restrict j l c (ratio j c a) = ratio (cutMap j l) c a :=
  DFunLike.congr_fun (restrict_comp j l c) (dehomCoeff k (position c) (X (position a)))

variable {A : Type v} [CommRing A] {c : Column} (e : Γ(Z,cell j c) ≃+* A)

def cutFrom : A →+* Γ((divisor j l).subscheme,cell (cutMap j l) c) :=
  (restrict j l c).comp e.symm.toRingHom

theorem cutFrom_surjective : Function.Surjective (cutFrom j l e) :=
  (restrict_surjective j l c).comp e.symm.surjective

theorem cutFrom_kernel : RingHom.ker (cutFrom j l e) = Ideal.span {e (readForm j l c)} := by
  rw [cutFrom, ← RingHom.comap_ker, restrict_kernel]
  have eq : readForm j l c = e.symm (e (readForm j l c)) := (e.symm_apply_apply _).symm
  conv_lhs => rw [eq]
  have im : Ideal.span {e.symm (e (readForm j l c))} =
      (Ideal.span {e (readForm j l c)}).map e.symm.toRingHom := by
    rw [Ideal.map_span, Set.image_singleton] <;> rfl
  rw [im]
  exact Ideal.comap_map_of_bijective e.symm.toRingHom e.symm.bijective

theorem cutFrom_ratio (v : Column) :
    cutFrom j l e (e (ratio j c v)) = ratio (cutMap j l) c v := by
  change restrict j l c (e.symm (e _)) = _
  rw [RingEquiv.symm_apply_apply, restrict_ratio]

variable (k)

abbrev boundary := divisor (inclusion k) (axis k p)
abbrev boundaryEmbedding := cutMap (inclusion k) (axis k p)
abbrev BCell (a : Column) := Γ((boundary k).subscheme,cell (boundaryEmbedding k) a)

theorem boundary_ker : (boundaryEmbedding k).ker = familyIdeal (net k) ⊔ rowIdeal (axis k p) := by
  rw [boundaryEmbedding, cutMap_ker, memberKer]

theorem mem_boundary (x : member k) :
    x ∈ (boundary k).support ↔ x ∉ cell (inclusion k) p := by
  rw [boundary, divisor, Scheme.IdealSheafData.support_comap]
  exact Set.ext_iff.mp (ProjectiveSpectrum.Proj.support_zeroScheme_degreeSection_one
    (polyGrading k orderedDimension)
    (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top _ k) (axis k p)) ((inclusion k) x)

theorem boundary_cover [CharZero k] :
    TopologicalSpace.IsOpenCover (fun i : Fin 3 => cell (boundaryEmbedding k) (pivot i.succ)) := by
  have ref : familyIdeal (net k) ≤ (boundaryEmbedding k).ker := by
    rw [boundary_ker]; exact le_sup_left
  apply eq_top_iff.mpr
  intro x _
  have cov : x ∈ ⨆ i : Fin 4, cell (boundaryEmbedding k) (pivot i) := by
    rw [reference_cover (boundaryEmbedding k) ref]
    trivial
  obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp cov
  apply TopologicalSpace.Opens.mem_iSup.mpr
  cases i using Fin.cases with
  | zero =>
    have sup : (boundary k).subschemeι x ∈ (boundary k).support :=
      (Set.ext_iff.mp (Scheme.IdealSheafData.range_subschemeι (boundary k)) _).mp ⟨x,rfl⟩
    exact ((mem_boundary k _).mp sup hi).elim
  | succ i => exact ⟨i,hi⟩

end
end FanoThreefolds.PanelE.GenusTwelve.Reference
