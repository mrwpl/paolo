import Negativity.ProjectiveSecondCoordinatePolynomial

/-! Dimension of the standard projective line over an arbitrary field. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

private local instance {k : Type u} [Field k] : GradedAlgebra (standardGrading k) :=
  MvPolynomial.gradedAlgebra

private def schemeIsoOrderIso {X Y : Scheme.{u}} (e : X ≅ Y) : X ≃o Y :=
  OrderIso.ofHomInv
    ⟨e.hom.base, e.hom.continuous.specialization_monotone⟩
    ⟨e.inv.base, e.inv.continuous.specialization_monotone⟩
    (by ext x; simp)
    (by ext x; simp)

theorem schemeKrullDim_eq_of_iso {X Y : Scheme.{u}} (e : X ≅ Y) :
    Order.krullDim X = Order.krullDim Y :=
  Order.krullDim_eq_of_orderIso (schemeIsoOrderIso e)

theorem specKrullDim_eq_ringKrullDim (R : CommRingCat.{u}) :
    Order.krullDim (Spec R) = ringKrullDim R := by
  rw [Order.krullDim_eq_of_orderIso (specOrderIsoPrimeSpectrum R),
    Order.krullDim_orderDual]
  rfl

theorem projectiveBasicOpen_krullDim (k : Type u) [Field k] (i : Fin 2) :
    Order.krullDim
      ((Proj.basicOpen (standardGrading k) (MvPolynomial.X i)).toScheme) = 1 := by
  have h := schemeKrullDim_eq_of_iso
    (Proj.basicOpenIsoSpec (standardGrading k) (MvPolynomial.X i)
      (by
        rw [standardGrading, MvPolynomial.homogeneousSubmodule_one_eq_span_X]
        exact Submodule.subset_span ⟨i, rfl⟩) (by decide : 0 < 1))
  rw [h, specKrullDim_eq_ringKrullDim]
  fin_cases i
  · exact firstProjectiveChartRing_krullDim k
  · exact secondProjectiveChartRing_krullDim k

/-- A scheme's Krull dimension is the supremum of the dimensions of the
members of an open cover. The proof uses preservation of point coheight under
open immersions. -/
theorem schemeKrullDim_eq_iSup_openCover {X : Scheme.{u}} {ι : Type*}
    (U : ι → X.Opens) (hU : ⨆ i, U i = ⊤) :
    Order.krullDim X = ⨆ i, Order.krullDim (U i).toScheme := by
  apply le_antisymm
  · rw [Order.krullDim_eq_iSup_coheight]
    apply iSup_le
    intro x
    have hx : x ∈ ⨆ i, U i := by rw [hU]; trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    let y : (U i).toScheme := ⟨x, hi⟩
    have hc : Order.coheight ((U i).ι.base y) = Order.coheight y :=
      coheight_eq_of_isOpenImmersion (U i).ι
    calc
      (↑(Order.coheight x) : WithBot ℕ∞) = ↑(Order.coheight y) := by simpa [y] using congrArg (fun d : ℕ∞ => (d : WithBot ℕ∞)) hc
      _ ≤ Order.krullDim (U i).toScheme := Order.coheight_le_krullDim y
      _ ≤ ⨆ i, Order.krullDim (U i).toScheme := le_iSup_of_le i le_rfl
  · apply iSup_le
    intro i
    rw [Order.krullDim_eq_iSup_coheight]
    apply iSup_le
    intro y
    have hc : Order.coheight ((U i).ι.base y) = Order.coheight y :=
      coheight_eq_of_isOpenImmersion (U i).ι
    calc
      (↑(Order.coheight y) : WithBot ℕ∞) = ↑(Order.coheight ((U i).ι.base y)) := by rw [hc]
      _ ≤ Order.krullDim X := Order.coheight_le_krullDim _

theorem projectiveLine_krullDim (k : Type u) [Field k] :
    Order.krullDim (projectiveLine k) = 1 := by
  let U : Fin 2 → (projectiveLine k).Opens := fun i =>
    Proj.basicOpen (standardGrading k) (MvPolynomial.X i)
  rw [schemeKrullDim_eq_iSup_openCover U (projectiveLine_basicOpen_cover (k := k))]
  simp [U, projectiveBasicOpen_krullDim]

end Negativity
