import FanoThreefolds.ClaudeDeformationInvariantsUnit03
import MMP.AlgebraicGeometry.Resolution.Surface.NegativeDefinite.SurfaceMatrix

/-!
# Unit 04: the numerical Picard number is invariant under over-field isomorphism

Actual proof.  For `e : X ≅ Z` with `e ≫ s_Z = s_X`:

* `e` maps the generic point of a proper curve to the generic point of a proper curve: the
  reduced closures are isomorphic over `e`
  (`MMP.Threefold.Resolution.exists_curveSubschemeAt_iso`, an isomorphism being an open
  immersion with full image), so dimension and properness transfer;
* the degree of `L` on the image curve is the degree of `e^* L` on the curve
  (`MMP.Threefold.Resolution.degreeOn_eq_of_iso_comp`, `MMP.Threefold.Resolution.degreeOn_comp`);
* hence push-forward of 1-cycles along `e` is a linear equivalence `Z₁(X)_ℝ ≃ Z₁(Z)_ℝ` carrying
  numerically trivial cycles onto numerically trivial cycles, and it descends to
  `N₁(X) ≃ N₁(Z)`; ranks agree.
-/

open AlgebraicGeometry CategoryTheory
universe u
namespace FanoThreefolds.PanelF.Claude20261208
open FanoThreefolds.PanelF.API20261208

section CurveTransport

variable {k : Type u} [Field k] {X Z : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  {sZ : Z ⟶ Spec (.of k)}

theorem isProperCurve_of_iso (e : X ≅ Z) (he : e.hom ≫ sZ = sX) {x : X}
    (h : MMP.Mori.IsProperCurve sX x) : MMP.Mori.IsProperCurve sZ (e.hom x) := by
  obtain ⟨f, hf⟩ := MMP.Threefold.Resolution.exists_curveSubschemeAt_iso e.hom x rfl
    (fun z _ => ⟨e.inv z, Scheme.inv_hom_apply e z⟩)
  refine ⟨?_, ?_⟩
  · exact ((Scheme.homeoOfIso f).isHomeomorph.topologicalKrullDim_eq).symm.trans h.dim_eq
  · have hP := h.isProper
    have hcomp : MMP.Mori.curveSubschemeAtι (e.hom x) ≫ sZ =
        f.inv ≫ (MMP.Mori.curveSubschemeAtι x ≫ sX) := by
      rw [← he, ← Category.assoc (MMP.Mori.curveSubschemeAtι x) e.hom sZ, ← hf]
      simp
    rw [hcomp]
    infer_instance

/-- The image of a proper curve under an isomorphism over `k`. -/
noncomputable def curveMap (e : X ≅ Z) (he : e.hom ≫ sZ = sX) (C : MMP.Mori.ProperCurve sX) :
    MMP.Mori.ProperCurve sZ :=
  ⟨e.hom C.point, isProperCurve_of_iso e he C.isProperCurve⟩

theorem iso_symm_comp (e : X ≅ Z) (he : e.hom ≫ sZ = sX) : e.symm.hom ≫ sX = sZ := by
  rw [← he]
  simp

theorem curveMap_symm_curveMap (e : X ≅ Z) (he : e.hom ≫ sZ = sX)
    (C : MMP.Mori.ProperCurve sX) :
    curveMap e.symm (iso_symm_comp e he) (curveMap e he C) = C :=
  MMP.Mori.ProperCurve.ext (Scheme.hom_inv_apply e C.point)

theorem curveMap_curveMap_symm (e : X ≅ Z) (he : e.hom ≫ sZ = sX)
    (D : MMP.Mori.ProperCurve sZ) :
    curveMap e he (curveMap e.symm (iso_symm_comp e he) D) = D :=
  MMP.Mori.ProperCurve.ext (Scheme.inv_hom_apply e D.point)

theorem degree_curveMap (e : X ≅ Z) (he : e.hom ≫ sZ = sX) (C : MMP.Mori.ProperCurve sX)
    (L : Z.Modules) [SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2 L] :
    (curveMap e he C).degree k L = C.degree k ((Scheme.Modules.pullback e.hom).obj L) := by
  subst he
  obtain ⟨f, hf⟩ := MMP.Threefold.Resolution.exists_curveSubschemeAt_iso e.hom C.point rfl
    (fun z _ => ⟨e.inv z, Scheme.inv_hom_apply e z⟩)
  have hC : IsProper (C.ι ≫ e.hom ≫ sZ) := C.isProperCurve.isProper
  have hC' : IsProper ((C.ι ≫ e.hom) ≫ sZ) := by
    rw [Category.assoc]
    exact hC
  have hD : IsProper ((curveMap e rfl C).ι ≫ sZ) := (curveMap e rfl C).isProperCurve.isProper
  have h1 := MMP.Threefold.Resolution.degreeOn_eq_of_iso_comp k sZ (C.ι ≫ e.hom)
    (curveMap e rfl C).ι C.dim_le (curveMap e rfl C).dim_le f hf L
  have h2 := MMP.Threefold.Resolution.degreeOn_comp k sZ e.hom C.ι C.dim_le L
  exact h1.symm.trans h2

theorem oneCycleDegree_mapDomain (e : X ≅ Z) (he : e.hom ≫ sZ = sX) (L : Z.Modules)
    [SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2 L]
    (c : MMP.Mori.OneCycle ℝ sX) :
    MMP.Mori.OneCycle.degree ℝ sZ L (Finsupp.mapDomain (curveMap e he) c) =
      MMP.Mori.OneCycle.degree ℝ sX ((Scheme.Modules.pullback e.hom).obj L) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, map_add, ha, hb]
  | single C r =>
    rw [Finsupp.mapDomain_single, MMP.Mori.OneCycle.degree_apply,
      MMP.Mori.OneCycle.degree_apply, Finsupp.sum_single_index (by simp),
      Finsupp.sum_single_index (by simp), degree_curveMap]

theorem mapDomain_mem_numericallyTrivial (e : X ≅ Z) (he : e.hom ≫ sZ = sX)
    {c : MMP.Mori.OneCycle ℝ sX} (hc : c ∈ MMP.Mori.OneCycle.numericallyTrivial sX) :
    Finsupp.mapDomain (curveMap e he) c ∈ MMP.Mori.OneCycle.numericallyTrivial sZ := by
  rw [MMP.Mori.OneCycle.mem_numericallyTrivial] at hc ⊢
  intro L _
  rw [oneCycleDegree_mapDomain]
  exact hc _

/-- Push-forward of real 1-cycles along an isomorphism over `k`. -/
noncomputable def cycleEquiv (e : X ≅ Z) (he : e.hom ≫ sZ = sX) :
    MMP.Mori.OneCycle ℝ sX ≃ₗ[ℝ] MMP.Mori.OneCycle ℝ sZ where
  toFun c := Finsupp.mapDomain (curveMap e he) c
  map_add' _ _ := Finsupp.mapDomain_add
  map_smul' r c := Finsupp.mapDomain_smul r c
  invFun d := Finsupp.mapDomain (curveMap e.symm (iso_symm_comp e he)) d
  left_inv c := by
    change Finsupp.mapDomain _ (Finsupp.mapDomain _ c) = c
    rw [← Finsupp.mapDomain_comp]
    have hid : (curveMap e.symm (iso_symm_comp e he) ∘ curveMap e he) = id :=
      funext fun C => curveMap_symm_curveMap e he C
    rw [hid, Finsupp.mapDomain_id]
  right_inv d := by
    change Finsupp.mapDomain _ (Finsupp.mapDomain _ d) = d
    rw [← Finsupp.mapDomain_comp]
    have hid : (curveMap e he ∘ curveMap e.symm (iso_symm_comp e he)) = id :=
      funext fun D => curveMap_curveMap_symm e he D
    rw [hid, Finsupp.mapDomain_id]

theorem picardNumber_eq_of_iso (e : X ≅ Z) (he : e.hom ≫ sZ = sX) :
    MMP.Mori.picardNumber sX = MMP.Mori.picardNumber sZ := by
  have hmap : (MMP.Mori.OneCycle.numericallyTrivial sX).map
      (cycleEquiv e he : MMP.Mori.OneCycle ℝ sX →ₗ[ℝ] MMP.Mori.OneCycle ℝ sZ) =
      MMP.Mori.OneCycle.numericallyTrivial sZ := by
    apply le_antisymm
    · rintro _ ⟨c, hc, rfl⟩
      exact mapDomain_mem_numericallyTrivial e he hc
    · intro d hd
      refine ⟨(cycleEquiv e he).symm d, ?_, (cycleEquiv e he).apply_symm_apply d⟩
      exact mapDomain_mem_numericallyTrivial e.symm (iso_symm_comp e he) hd
  show (Module.rank ℝ (MMP.Mori.NumericalCurveClasses sX)).toENat =
    (Module.rank ℝ (MMP.Mori.NumericalCurveClasses sZ)).toENat
  exact congrArg Cardinal.toENat
    (Submodule.Quotient.equiv _ _ (cycleEquiv e he) hmap).rank_eq

end CurveTransport

variable {k : Type u} [Field k]

theorem hasPicardNumber_iff_of_overIso {X Z : SchemeOverField k} (iso : OverIso X Z)
    (fX : FanoMember X) (rho : ℕ∞) : HasPicardNumber X rho ↔ HasPicardNumber Z rho := by
  have fZ : FanoMember Z := (fano_iso_compatibility _ _ iso).1 fX
  obtain ⟨e, tri⟩ := iso
  have hρ := picardNumber_eq_of_iso e tri
  obtain ⟨projX, -, -, -⟩ := fX
  obtain ⟨projZ, -, -, -⟩ := fZ
  constructor
  · rintro ⟨_, hv⟩
    exact ⟨projZ, hρ.symm.trans hv⟩
  · rintro ⟨_, hv⟩
    exact ⟨projX, hρ.trans hv⟩

/-- All three primary invariants are unchanged by an over-field isomorphism of Fano members. -/
theorem primaryInvariantsAgree_of_overIso {X Z : SchemeOverField k} (fX : FanoMember X)
    (iso : OverIso X Z) : PrimaryInvariantsAgree X Z :=
  ⟨hasPicardNumber_iff_of_overIso iso fX, anticanonicalDivisible_iff_of_overIso iso,
    hasAnticanonicalVolume_iff_of_overIso iso⟩

end FanoThreefolds.PanelF.Claude20261208
