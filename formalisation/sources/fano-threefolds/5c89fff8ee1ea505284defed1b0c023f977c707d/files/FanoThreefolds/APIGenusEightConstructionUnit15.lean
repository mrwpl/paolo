import FanoThreefolds.APIGenusEightConstructionUnit07

/-! Local presentations. All sheaf-ideal manipulations here use only the value
of an ideal on a standard affine, not a construction of the global Grassmannian. -/
open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
universe u
namespace FanoThreefolds.PanelE.API20261208.GenusEight.Frame
attribute [local instance] MvPolynomial.gradedAlgebra
set_option Elab.async false
variable {k : Type u} [Field k]
noncomputable abbrev pivotOpen (k : Type u) [Field k] (t : Fin 15) : (AlgebraicGeometry.Proj (polyGrading k 14)).affineOpens :=
  ⟨Proj.basicOpen (polyGrading k 14) (X t), isAffineOpen_basicOpen_X (R := k) t⟩

private theorem sum_values {ι : Type*} (I : ι → (AlgebraicGeometry.Proj (polyGrading k 14)).IdealSheafData)
    (p : ι → MvPolynomial (Fin 14) k) (t : Fin 15)
    (h : ∀ i, (I i).ideal (pivotOpen k t) = Ideal.span {sectionsChartEquiv k t (p i)}) :
    (⨆ i, I i).ideal (pivotOpen k t) = (Ideal.span (Set.range p)).map (sectionsChartEquiv k t).toRingHom := by
  rw [Scheme.IdealSheafData.ideal_iSup, iSup_apply, Ideal.span_range_eq_iSup, Ideal.map_iSup]
  congr 1; funext i; rw [Ideal.map_span, Set.image_singleton]; exact h i

variable {Y : Scheme.{u}} (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 14)) [IsClosedImmersion j]

theorem kernel_of_pivot_value (t : Fin 15) (J : Ideal (MvPolynomial (Fin 14) k))
    (h : j.ker.ideal (pivotOpen k t) = J.map (sectionsChartEquiv k t).toRingHom) : RingHom.ker (chartPresentation j t) = J := by
  let U := pivotOpen k t
  let e := sectionsChartEquiv k t
  change (RingHom.ker (j.app U.1).hom).comap e.toRingHom = J
  rw [← Scheme.Hom.ker_apply, h]; exact Ideal.comap_map_of_bijective e.toRingHom e.bijective (I := J)

theorem family_kernel_of_values {ι : Type*} (I : ι → (AlgebraicGeometry.Proj (polyGrading k 14)).IdealSheafData)
    (p : ι → MvPolynomial (Fin 14) k) (t : Fin 15) (ker : j.ker = ⨆ i, I i)
    (h : ∀ i, (I i).ideal (pivotOpen k t) = Ideal.span {sectionsChartEquiv k t (p i)}) :
    RingHom.ker (chartPresentation j t) = Ideal.span (Set.range p) :=
  kernel_of_pivot_value j t _ ((congrArg (·.ideal (pivotOpen k t)) ker).trans (sum_values I p t h))

noncomputable def cutMap {ι : Type*} (L : ι → polyGrading k 14 1) (t : Fin 15) :=
  (Ideal.Quotient.mk (Ideal.span (Set.range fun i => minorSubst k t (dehomCoeff k t (L i).val)))).comp (minorSubst k t).toRingHom

theorem cut_kernel_of_values {ι : Type*} (L : ι → polyGrading k 14 1)
    (G : (AlgebraicGeometry.Proj (polyGrading k 14)).IdealSheafData) (I : ι → (AlgebraicGeometry.Proj (polyGrading k 14)).IdealSheafData)
    (ker : j.ker = G ⊔ ⨆ i, I i) (t : Fin 15)
    (hg : G.ideal (pivotOpen k t) = (RingHom.ker (minorSubst k t).toRingHom).map (sectionsChartEquiv k t).toRingHom)
    (hl : ∀ i, (I i).ideal (pivotOpen k t) = Ideal.span {sectionsChartEquiv k t (dehomCoeff k t (L i).val)}) :
    RingHom.ker (cutMap L t) = RingHom.ker (chartPresentation j t) := by
  let J := Ideal.span (Set.range fun i => dehomCoeff k t (L i).val)
  have mapJ : J.map (minorSubst k t).toRingHom = Ideal.span (Set.range fun i => minorSubst k t (dehomCoeff k t (L i).val)) := by
    rw [Ideal.map_span, ← Set.range_comp]; rfl
  rw [cutMap,← RingHom.comap_ker,Ideal.mk_ker,← mapJ,
    Ideal.comap_map_of_surjective' (minorSubst k t).toRingHom (minorSubst_surjective k t) J,sup_comm]
  symm; apply kernel_of_pivot_value
  rw [ker,Scheme.IdealSheafData.ideal_sup,Pi.sup_apply,Ideal.map_sup,hg,sum_values I _ t hl]

theorem grassmann_value_of_quadrics (I : Fin 15 → (AlgebraicGeometry.Proj (polyGrading k 14)).IdealSheafData)
    (p : Fin 15 → MvPolynomial (Fin 14) k) (t : Fin 15)
    (h : ∀ i, (I i).ideal (pivotOpen k t) = Ideal.span {sectionsChartEquiv k t (p i)})
    (hq : RingHom.ker (minorSubst k t).toRingHom = Ideal.span (Set.range p)) :
    (⨆ i, I i).ideal (pivotOpen k t) = (RingHom.ker (minorSubst k t).toRingHom).map (sectionsChartEquiv k t).toRingHom :=
  (sum_values I p t h).trans (congrArg (Ideal.map (sectionsChartEquiv k t).toRingHom) hq.symm)

/-- Identify two surjective presentations using their common kernel. -/
noncomputable def samePresentation {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : A →+* C) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : RingHom.ker f = RingHom.ker g) : B ≃+* C :=
  ((RingHom.quotientKerEquivOfSurjective hf).symm.trans (Ideal.quotEquivOfEq h)).trans (RingHom.quotientKerEquivOfSurjective hg)

theorem samePresentation_apply {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : A →+* C) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : RingHom.ker f = RingHom.ker g) (a : A) : samePresentation f g hf hg h (f a) = g a :=
  congrArg (fun b => (RingHom.quotientKerEquivOfSurjective hg) (Ideal.quotEquivOfEq h b))
    (RingHom.quotientKerEquivOfSurjective_symm_apply hf a)

end FanoThreefolds.PanelE.API20261208.GenusEight.Frame
