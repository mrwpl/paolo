import DelPezzo.CastelnuovoCoefficientSpecialization
import DelPezzo.CastelnuovoCubicCoefficients
import DelPezzo.CastelnuovoCubicDegree
import DelPezzo.CastelnuovoCubicSmoothLocus
import DelPezzo.CastelnuovoMarkedEuler
import DelPezzo.CastelnuovoPrimitiveSquare
import DelPezzo.CastelnuovoSurfaceRefinement

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace MvPolynomial
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open Stacks.ProjectiveCohomology
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)

universe u

namespace DelPezzo

noncomputable section

namespace LowDegreeIncidence.Cubic

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance_reducible] ProjectiveSpectrum.top
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose AlgebraicGeometry.Proj

variable {k : Type u} [Field k]

private local instance invertible_cubic_twist :
    AlgebraicGeometry.SheafOfModules.IsInvertible (AlgebraicGeometry.Proj (polyGrading k 3)).sheaf.obj
      (AlgebraicGeometry.Proj (polyGrading k 3)).ringCatSheaf.property (twistingSheaf (polyGrading k 3) 3) :=
  ProjectiveSpectrum.Proj.algebraicGeometry_isInvertible_twistingSheaf _
    (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 4) k) _

set_option maxHeartbeats 1000000 in
private theorem eval_coordinateMap {K : Type u} [Field K] [Algebra k K] (x : Fin 20 → K) :
    (fun j => aeval x (coordinateMap k (X j))) = coefficients x := by
  funext j
  fin_cases j <;> simp [coordinateMap, coefficients]

/-- On any smooth integral cubic surface the Euler characteristic of some invertible
sheaf is smaller than that of the structure sheaf, over the original coefficient field. -/
theorem hasEulerLineBundle_of_smooth_cubic [IsAlgClosed k] [CharZero k]
    (a : Fin 20 → k) (ha : (homogeneousForm a : MvPolynomial (Fin 4) k) ≠ 0)
    [Smooth (familyToBase a)] [IsIntegral (familyIdeal a).subscheme]
    (hd : topologicalKrullDim (familyIdeal a).subscheme = 2) :
    HasEulerLineBundle (· < ·) (familyToBase a) := by
  let R := MvPolynomial (Fin 20) k
  let x₀ := (X : Fin 20 → R)
  let f := familyToBase x₀
  let b := Spec.map (CommRingCat.ofHom (MvPolynomial.eval a))
  obtain ⟨i, hi⟩ := exists_isPullback_evaluation a
  obtain ⟨V, hbV, hsV, hpV⟩ := exists_mem_open_smooth_proper_family a ha
  letI : Smooth (f ∣_ V) := hsV
  letI : IsProper (f ∣_ V) := hpV
  obtain ⟨U, hbU, hsU, hpU, hgeom⟩ :=
    exists_open_surface_fibres_on_smooth_proper_locus f b i (familyToBase a) hi hd V hbV
  letI : Smooth (f ∣_ U) := hsU
  letI : IsProper (f ∣_ U) := hpU
  apply hasEulerLineBundle_of_dominant_polynomialMarking (P := (· < ·)) (coordinateMap k)
    (isDominant_coefficientMorphism k) f a U hbU i (familyToBase a) hi
  intro K _ _ x
  dsimp only
  rw [eval_coordinateMap]
  intro hmem
  let c := coefficients x
  let r := (MvPolynomial.aeval (R := k) c).toRingHom
  have hsp := exists_isPullback_family r x₀
  have hrc : r ∘ x₀ = c := funext fun n => MvPolynomial.aeval_X c n
  rw [hrc] at hsp
  obtain ⟨j, hj⟩ := hsp
  let v := polynomialCoefficientPoint (k := k) c
  let t := familyToBase c
  obtain ⟨hp, hs, _, ht, hdim⟩ := hgeom K v (familyIdeal c).subscheme j t hj hmem
  letI : IsProper t := hp
  letI : Smooth t := hs
  letI : IsIntegral (familyIdeal c).subscheme := ht
  obtain ⟨e, he⟩ := exists_quotientIso_family c
  obtain ⟨l, hl, hbase⟩ := exists_embedded_line x
  letI : IsClosedImmersion l := hl
  have hline : (l ≫ e.hom) ≫ t = projToSpecCoeff K 1 :=
    (Category.assoc _ _ _).trans ((congrArg (l ≫ ·) he).trans
      (hbase.trans (projToSpecCoeff_eq_projModelToSpec K 1).symm))
  obtain ⟨L, hL, hχ⟩ := exists_lineBundle_euler_add_one_of_closed_projectiveLine t hdim (l ≫ e.hom) hline
  exact ⟨_, j, t, hj, L, hL, by omega⟩

/-- Transport the cubic obstruction to a surface identified over the field with the
zero scheme of any nonzero homogeneous cubic in the ordinary projective three-space. -/
theorem hasEulerLineBundle_of_cubic_model [IsAlgClosed k] [CharZero k] {T : Scheme.{u}}
    (s : T ⟶ Spec (.of k)) [Smooth s] [IsIntegral T] (hd : topologicalKrullDim T = 2)
    (F : polyGrading k 3 3) (hF : (F : MvPolynomial (Fin 4) k) ≠ 0) :
    let I := zeroScheme (AlgebraicGeometry.Proj (polyGrading k 3)) (twistingSheaf (polyGrading k 3) 3)
      (degreeSection (polyGrading k 3) 3 F)
    ∀ e : T ≅ I.subscheme, e.hom ≫ I.subschemeι ≫ projToSpecCoeff k 3 = s →
      HasEulerLineBundle (· < ·) s := by
  obtain ⟨a, rfl⟩ := homogeneousForm_surjective F
  change ∀ e : T ≅ (familyIdeal a).subscheme,
    e.hom ≫ (familyIdeal a).subschemeι ≫ projToSpecCoeff k 3 = s → HasEulerLineBundle (· < ·) s
  intro e he
  have he' : e.hom ≫ familyToBase a = s := by
    exact (congrArg (fun g => e.hom ≫ (familyIdeal a).subschemeι ≫ g)
      (projToSpecCoeff_eq_projModelToSpec k 3).symm).trans he
  have heinv : familyToBase a = e.inv ≫ s :=
    (e.inv_hom_id_assoc (familyToBase a)).symm.trans (congrArg (e.inv ≫ ·) he')
  letI : Smooth (familyToBase a) := heinv.symm ▸ (inferInstance : Smooth (e.inv ≫ s))
  letI : Nonempty (familyIdeal a).subscheme := ⟨e.hom (Classical.choice (inferInstance : Nonempty T))⟩
  letI : IsIntegral (familyIdeal a).subscheme := isIntegral_of_isOpenImmersion e.inv
  have hdim := (IsHomeomorph.topologicalKrullDim_eq _ e.inv.homeomorph.isHomeomorph).trans hd
  exact hasEulerLineBundle_of_iso s (familyToBase a) e he' (hasEulerLineBundle_of_smooth_cubic a hF hdim)

end LowDegreeIncidence.Cubic

namespace CastelnuovoSurface

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] (A : CastelnuovoSurface k)
variable [AlgebraicGeometry.IsProjectiveVariety k A.s] [Smooth A.s]
variable [IsLocallyNoetherian A.X] [IsNormal A.X] [CompactSpace A.X]

/-- The primitive positive alternative of degree three is impossible. A minimal
Castelnuovo surface with canonical square three has a canonical-negative smooth
rational prime of nonnegative self-intersection over the original field. -/
theorem hasCanonicalNegativeSmoothRationalPrime_of_square_eq_three (hm : A.IsMinimal)
    (K : MMP.Mori.Divisor A.X) (hK : A.IsCanonical K) (hd : A.divisorPair K K = 3) :
    A.HasCanonicalNegativeSmoothRationalPrime K := by
  by_contra hn
  obtain h | ⟨_, hamp, _, _⟩ := A.smoothRationalPrime_or_canonical_generates hm K hK
  · exact hn h
  letI : IsIntegral A.X := A.surface.1.toIsVariety.toIsIntegral
  obtain ⟨F, hF, e, he, _, _⟩ := A.degreeThree_anticanonical_cubic_model hm K hK hd hamp hn
  obtain ⟨L, hL, hlt⟩ :=
    LowDegreeIncidence.Cubic.hasEulerLineBundle_of_cubic_model A.s A.surface.2.2 F hF e he
  letI := hL
  exact hn (A.exists_smoothRationalPrime_of_euler_lt_unit hm K hK L hlt)

end CastelnuovoSurface

end

end DelPezzo
