import DelPezzo.GeneralPositionOpenProduct
import DelPezzo.GeneralPositionOpenChartData
import DelPezzo.GeneralPositionOpenChartPoints
import DelPezzo.GeneralPositionOpenRank

open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial

universe u

namespace DelPezzo.PlaneConfiguration

noncomputable section

variable (k : Type u) [Field k] {r : ℕ}

/-- The chart of the configuration scheme specified by one pivot per marked point. -/
def patch (c : Fin r → Fin 3) : (space k r).left.Opens :=
  ⨅ j : Fin r, (projection k r j).left ⁻¹ᵁ pivotOpen k (c j)

def patchBase (c : Fin r → Fin 3) : (patch k c).toScheme ⟶ base k :=
  (patch k c).ι ≫ (space k r).hom

private theorem patchProjection_range (c : Fin r → Fin 3) (j : Fin r) :
    ⊤ ≤ ((patch k c).ι ≫ (projection k r j).left) ⁻¹ᵁ pivotOpen k (c j) := by
  intro z _
  have h : patch k c ≤ (projection k r j).left ⁻¹ᵁ pivotOpen k (c j) := iInf_le _ j
  exact h z.property

/-- A polynomial in the coordinates of one marked point is a regular function
on the entire product chart. -/
def patchPolynomial (c : Fin r → Fin 3) (j : Fin r) :
    MvPolynomial (Fin 2) k →+* Γ((patch k c).toScheme, ⊤) :=
  chartPull k ((patch k c).ι ≫ (projection k r j).left) (c j) (patchProjection_range k c j)

theorem mem_patch_iff (c : Fin r → Fin 3) (q : Fin r → Point k) :
    (pack k r q).left (IsLocalRing.closedPoint k) ∈ patch k c ↔
      ∀ j, value k (q j) ∈ pivotOpen k (c j) := by
  unfold patch
  rw [← SetLike.mem_coe, Opens.coe_iInf, Set.mem_iInter]
  apply forall_congr'
  intro j
  change ((pack k r q).left ≫ (projection k r j).left) (IsLocalRing.closedPoint k) ∈ pivotOpen k (c j) ↔
    (q j).left (IsLocalRing.closedPoint k) ∈ pivotOpen k (c j)
  rw [pack_projection k r q j]

theorem exists_mem_patch (q : Fin r → Point k) :
    ∃ c : Fin r → Fin 3, (pack k r q).left (IsLocalRing.closedPoint k) ∈ patch k c := by
  classical
  have choosePivot (j : Fin r) : ∃ i : Fin 3, value k (q j) ∈ pivotOpen k i := by
    have h : value k (q j) ∈ (⨆ i : Fin 3, pivotOpen k i) := by
      rw [show (⨆ i : Fin 3, pivotOpen k i) = ⊤ from Stacks.ProjectiveChart.iSup_basicOpen_X_eq_top k 2]
      trivial
    exact Opens.mem_iSup.mp h
  exact ⟨fun j => (choosePivot j).choose, (mem_patch_iff k _ q).2 fun j => (choosePivot j).choose_spec⟩

private theorem appLE_of_eq {W Y : Scheme.{u}} {f g : W ⟶ Y} (h : f = g)
    (U : Y.Opens) (V : W.Opens) (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) :
    f.appLE U V hf = g.appLE U V hg := by subst g; rfl

/-- Evaluating a chart function at a lifted configuration evaluates its polynomial
at the ordinary affine coordinates of the indicated marked point. -/
theorem pointEval_patchPolynomial (c : Fin r → Fin 3) (q : Fin r → Point k)
    (t : base k ⟶ (patch k c).toScheme) (ht : t ≫ (patch k c).ι = (pack k r q).left)
    (hp : ∀ j, value k (q j) ∈ pivotOpen k (c j)) (j : Fin r) (f : MvPolynomial (Fin 2) k) :
    pointEval t (patchPolynomial k c j f) = eval (chartCoords k (q j) (c j) (hp j)) f := by
  let g := (patch k c).ι ≫ (projection k r j).left
  let U := pivotOpen k (c j)
  have he : t ≫ g = (q j).left := by
    change t ≫ (patch k c).ι ≫ (projection k r j).left = _
    rw [← Category.assoc, ht, pack_projection]
  have hs : g.appLE U ⊤ (patchProjection_range k c j) ≫ t.appTop =
      (q j).left.appLE U ⊤ (point_range_le k (q j) (c j) (hp j)) := by
    change _ ≫ t.app ⊤ = _
    rw [t.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    exact appLE_of_eq he _ _ _ _
  refine Eq.trans ?_ (DFunLike.congr_fun (chartEval_eq_eval k (q j) (c j) (hp j)) f)
  exact congrArg (fun h : Γ((plane k).left, U) ⟶ Γ(base k, ⊤) =>
    (Scheme.ΓSpecIso (CommRingCat.of k)).hom (h (Stacks.ProjectiveChart.sectionsChartEquiv k (c j) f))) hs

end

end DelPezzo.PlaneConfiguration
