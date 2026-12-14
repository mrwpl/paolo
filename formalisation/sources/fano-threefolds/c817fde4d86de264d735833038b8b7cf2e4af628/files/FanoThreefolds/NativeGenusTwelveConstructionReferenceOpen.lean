import FanoThreefolds.NativeGenusTwelveConstructionPresentation
import FanoThreefolds.NativeGenusTwelveConstructionReferenceAlgebra
import FanoThreefolds.NativeGenusTwelveConstructionReferenceCover
import FanoThreefolds.NativeGenusSevenExistenceFibrePrime
import FanoThreefolds.PanelEPointProjAtlas
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open FanoThreefolds.PanelE.PointProjAtlas (coordRatio overlap_eq_basicOpen)
open FanoThreefolds.PanelE.GenusSeven.Existence (mem_chart_basicOpen_iff)
universe u
namespace FanoThreefolds.PanelE.GenusTwelve.Reference
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra

variable (k : Type u) [Field k]

abbrev member := (familyIdeal (net k)).subscheme
abbrev inclusion := (familyIdeal (net k)).subschemeι

def axis (v : Column) : LinearForm k := ⟨X (position v),isHomogeneous_X k _⟩
def sliceRows : Fin 3 → LinearForm k := ![axis k p,axis k r,axis k s - axis k q]
def sliceIdeal := familyIdeal (net k) ⊔ ⨆ i, rowIdeal (sliceRows k i)

variable {k} {Z : Scheme.{u}} (j : Z ⟶ Plane k) [IsClosedImmersion j]

abbrev cell (v : Column) := subschemeChart j (position v)
abbrev ratio (c v : Column) := coordRatio j (position c) (position v)

theorem form_zero (l : LinearForm k) (le : rowIdeal l ≤ j.ker) (c : Column) :
    chartPresentation j (position c) (dehomCoeff k (position c) l.val) = 0 := by
  have mem : sectionsChartEquiv k (position c) (dehomCoeff k (position c) l.val) ∈
      j.ker.ideal (pivotOpen k c) := by
    apply Scheme.IdealSheafData.le_def.mp le (pivotOpen k c)
    rw [row_ideal_pivot]
    exact Ideal.subset_span (Set.mem_singleton _)
  rw [Scheme.Hom.ker_apply] at mem
  exact RingHom.mem_ker.mp mem

/-- Restricting the actual reference chart to any smaller closed subscheme
preserves all ordered coordinate ratios. -/
theorem frame_restrict (le : familyIdeal (net k) ≤ j.ker) (c : Column) :
    ∃ f : FrameRing k c →+* Γ(Z,cell j c),
      ∀ v, f (Grassmannian.plucker (taut k c) v) = ratio j c v := by
  let π := quotientMap (net k) c
  let g := chartPresentation j (position c)
  have sur : Function.Surjective π := Ideal.Quotient.mk_surjective.comp (substitution_surjective k c)
  have sub : RingHom.ker π ≤ RingHom.ker g := by
    rw [show RingHom.ker π = RingHom.ker (chartPresentation (inclusion k) (position c)) from
      presentation_kernel (inclusion k) (net k) (Scheme.IdealSheafData.ker_subschemeι _) c]
    have incl : (inclusion k).ker ≤ j.ker :=
      (Scheme.IdealSheafData.ker_subschemeι (familyIdeal (net k))).le.trans le
    have h := Scheme.IdealSheafData.le_def.mp incl (pivotOpen k c)
    rw [Scheme.Hom.ker_apply,Scheme.Hom.ker_apply] at h
    exact fun x hx => h (show sectionsChartEquiv k (position c) x ∈ _ from hx)
  let f := π.liftOfSurjective sur ⟨g,sub⟩
  refine ⟨f,fun v => ?_⟩
  have arg : Grassmannian.plucker (taut k c) v =
      π (dehomCoeff k (position c) (X (position v))) := by
    rw [taut,Grassmannian.plucker_map]
    exact (quotientMap_dehom_X (net k) c v).symm
  rw [arg]
  exact RingHom.liftOfSurjective_comp_apply π sur ⟨g,sub⟩ _

/-- The actual residue field sees precisely which of the projective coordinates
are nonzero. This includes nonclosed points. -/
theorem residue_frame [CharZero k] (le : familyIdeal (net k) ≤ j.ker) (x : Z) :
    ∃ (K : Type u) (_ : Field K) (_ : CharZero K) (c : Column)
      (φ : Γ(Z,cell j c) →+* K) (M : Frame K),
      Conditions M ∧ Normalized M c ∧ (∀ v, Grassmannian.plucker M v = φ (ratio j c v)) ∧
      ∀ v, x ∈ cell j v ↔ Grassmannian.plucker M v ≠ 0 := by
  have cov : x ∈ ⨆ v : Column, cell j v := by rw [show (⨆ v, cell j v) = ⊤ from chart_cover j]; trivial
  obtain ⟨c,hc⟩ := TopologicalSpace.Opens.mem_iSup.mp cov
  have aff : IsAffineOpen (cell j c) := isAffineOpen_subschemeChart j _
  let z : cell j c := ⟨x,hc⟩
  let P := aff.primeIdealOf z
  let K := P.asIdeal.ResidueField
  let φ := algebraMap Γ(Z,cell j c) K
  obtain ⟨f,hf⟩ := frame_restrict j le c
  let ψ := φ.comp f
  let M := (taut k c).map ψ
  letI : CharZero K := charZero_of_injective_ringHom (ψ.comp (coefficient k c)).injective
  have val (v : Column) : Grassmannian.plucker M v = φ (ratio j c v) := by
    rw [show M = (taut k c).map ψ from rfl,Grassmannian.plucker_map]
    exact congrArg φ (hf v)
  refine ⟨K,inferInstance,inferInstance,c,φ,M,(taut_conditions k c).map ψ,
    (taut_normalized k c).map ψ,val,fun v => ?_⟩
  have overlap : x ∈ cell j v ↔ x ∈ Z.basicOpen (ratio j c v) := by
    rw [ratio,← overlap_eq_basicOpen]
    exact ⟨fun h => ⟨hc,h⟩,fun h => h.2⟩
  rw [val,overlap]
  have zero : φ (ratio j c v) = 0 ↔ ratio j c v ∈ P.asIdeal := Ideal.algebraMap_residueField_eq_zero
  exact (mem_chart_basicOpen_iff aff z _).trans (not_congr zero).symm

def pivot : Fin 4 → Column := ![p,q,r,s]

theorem reference_cover [CharZero k] (le : familyIdeal (net k) ≤ j.ker) :
    (⨆ i : Fin 4, cell j (pivot i)) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨K,inst,zero,c,φ,M,cond,norm,_,mem⟩ := residue_frame j le x
  apply TopologicalSpace.Opens.mem_iSup.mpr
  rcases four_pivots ⟨c,norm.self_minor.trans_ne one_ne_zero⟩ cond with h | h | h | h
  · exact ⟨0,(mem p).mpr h⟩
  · exact ⟨1,(mem q).mpr h⟩
  · exact ⟨2,(mem r).mpr h⟩
  · exact ⟨3,(mem s).mpr h⟩

theorem slice_cover [CharZero k] (le : sliceIdeal k ≤ j.ker) : cell j q = ⊤ := by
  apply top_unique
  intro x _
  have base : familyIdeal (net k) ≤ j.ker := le_sup_left.trans le
  obtain ⟨K,inst,zero,c,φ,M,cond,norm,val,mem⟩ := residue_frame j base x
  have van (i : Fin 3) : chartPresentation j (position c)
      (dehomCoeff k (position c) (sliceRows k i).val) = 0 :=
    form_zero j _ ((le_iSup (fun t => rowIdeal (sliceRows k t)) i).trans (le_sup_right.trans le)) c
  have hp : ratio j c p = 0 := van 0
  have hr : ratio j c r = 0 := van 1
  have hs : ratio j c s = ratio j c q := by
    have sub : chartPresentation j (position c) (dehomCoeff k (position c)
        (X (position s) - X (position q))) = 0 := van 2
    rw [map_sub,map_sub] at sub
    exact sub_eq_zero.mp sub
  apply (mem q).mpr
  exact slice_pivot ⟨c,norm.self_minor.trans_ne one_ne_zero⟩
    ⟨cond,by rw [val,hp,map_zero],by rw [val,hr,map_zero],by rw [val,val,hs]⟩

end
end FanoThreefolds.PanelE.GenusTwelve.Reference
