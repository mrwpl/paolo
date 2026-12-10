import DelPezzo.ExceptionalClassPrimes
import StacksFrontier.AlgebraicGeometry.Curves.Models.MinimalModelNumericalType
import StacksFrontier.AlgebraicGeometry.EulerCharIso.SchemeIsoDegree
import StacksFrontier.AlgebraicGeometry.Scheme.Glueing.ProjectiveLineProjModel

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open MMP.Mori (Divisor)

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace DelPezzo.CastelnuovoSurface

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] (A : CastelnuovoSurface k)
variable [IsProjectiveVariety k A.s] [Smooth A.s] [IsLocallyNoetherian A.X]
  [IsNormal A.X] [CompactSpace A.X]

/-- For a projective-line presentation of an integral prime, the degree of the
restricted hyperplane sheaf agrees with the anticanonical divisor degree. -/
theorem primeDegree_of_projectiveLine_twist (K : Divisor A.X) (hK : A.IsCanonical K)
    (i : A.X ⟶ AlgebraicGeometry.Proj (polyGrading k 3))
    (pol : (Scheme.Modules.pullback i).obj (twistingSheaf (polyGrading k 3) 1) ≅
      anticanonicalBundle A.s)
    (P : MMP.Mori.PrimeDivisor A.X) (e : AlgebraicGeometry.Proj (polyGrading k 1) ≅ P.idealSheaf.subscheme)
    (he : e.hom ≫ P.idealSheaf.subschemeι ≫ A.s = projToSpecCoeff k 1)
    (d : ℤ) (et : (Scheme.Modules.pullback (e.hom ≫ P.idealSheaf.subschemeι ≫ i)).obj
      (twistingSheaf (polyGrading k 3) 1) ≅ twistingSheaf (polyGrading k 1) d) :
    A.primeDegree (-K) P = d := by
  letI : MMP.Mori.IsVariety k A.s := A.surface.1.toIsVariety
  letI : IsProper A.s := isProper_of_isProjectiveMorphism _ A.surface.1.isProjective
  letI : IsProper (projToSpecCoeff k 1) := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 1
  let sm := (MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1
  let cart := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme sm
  letI := (cart (-K)).isInvertibleModule_divisorialSheaf
  let H := twistingSheaf (polyGrading k 3) (1 : ℤ)
  let j := P.idealSheaf.subschemeι
  let M := (Scheme.Modules.pullback j).obj (-K).divisorialSheaf
  letI := isInvertible_pullbackObj j (-K).divisorialSheaf
  letI := isInvertible_pullbackObj e.hom M
  letI := Stacks.PicardUFD.isInvertible_twistingSheaf k 1 d
  obtain ⟨ek⟩ := anticanonicalDivisor_global_iso A.s sm hK (cart K)
  let eqM : (Scheme.Modules.pullback e.hom).obj M ≅ twistingSheaf (polyGrading k 1) d :=
    (Scheme.Modules.pullback e.hom).mapIso
      ((Scheme.Modules.pullback j).mapIso (ek ≪≫ pol.symm) ≪≫
        (Scheme.Modules.pullbackComp j i).app H) ≪≫
    (Scheme.Modules.pullbackComp e.hom (j ≫ i)).app H ≪≫ et
  let curve := MMP.Flips.isCurveIn_idealSheaf_of_topologicalKrullDim_eq_two
    A.surface.1.toIsVariety A.surface.2.2 P
  let hdim := (topologicalKrullDim_projectiveLineProj k).le
  have compare (q : AlgebraicGeometry.Proj (polyGrading k 1) ⟶ Spec (.of k)) [IsProper q]
      (hq : e.hom ≫ j ≫ A.s = q) :
      invertibleCurveDegree k (j ≫ A.s) curve.2.le M =
        invertibleCurveDegree k q hdim ((Scheme.Modules.pullback e.hom).obj M) := by
    subst q
    unfold invertibleCurveDegree
    congr 1
    · exact finsum_congr fun n => congrArg (fun z : ℕ => (-1 : ℤ)^n * (z : ℤ))
        (finrank_cohomologyOverField_pullback k e.hom (j ≫ A.s) M n).symm
    · exact finsum_congr fun n => congrArg (fun z : ℕ => (-1 : ℤ)^n * (z : ℤ))
        (finrank_cohomologyOverField_unit_pushforward k e.hom (j ≫ A.s) n).symm
  exact (compare (projToSpecCoeff k 1) he).trans
    ((invertibleCurveDegree_eq_of_iso k _ hdim eqM).trans
      (invertibleCurveDegree_twistingSheaf_projectiveLineProj k d))

/-- On a surface with the anticanonical hyperplane polarization, a prime is a
minus-one curve exactly when it is an over-field projective line carrying
the degree-one restriction of the ambient hyperplane bundle. -/
theorem isMinusOneCurve_iff_polarized_prime
    (i : A.X ⟶ AlgebraicGeometry.Proj (polyGrading k 3))
    (pol : (Scheme.Modules.pullback i).obj (twistingSheaf (polyGrading k 3) 1) ≅
      anticanonicalBundle A.s) (P : MMP.Mori.PrimeDivisor A.X) :
    MMP.Mori.IsMinusOneCurve A.s P ↔
      ∃ e : AlgebraicGeometry.Proj (polyGrading k 1) ≅ P.idealSheaf.subscheme,
        e.hom ≫ P.idealSheaf.subschemeι ≫ A.s = projToSpecCoeff k 1 ∧
        Nonempty ((Scheme.Modules.pullback (e.hom ≫ P.idealSheaf.subschemeι ≫ i)).obj
          (twistingSheaf (polyGrading k 3) 1) ≅ twistingSheaf (polyGrading k 1) 1) := by
  letI : MMP.Mori.IsVariety k A.s := A.surface.1.toIsVariety
  letI : IsProper A.s := isProper_of_isProjectiveMorphism _ A.surface.1.isProjective
  obtain ⟨K, hK⟩ := A.exists_canonicalRepresentative
  let E : Divisor A.X := Finsupp.single P 1
  have neg : A.primeDegree (-K) P = -A.divisorPair E K :=
    (A.divisorPair_single_eq_primeDegree P (-K)).symm.trans (A.divisorPair_neg_right E K)
  constructor
  · intro minus
    have one : A.primeDegree (-K) P = 1 := neg.trans
      ((congrArg Neg.neg ((A.isMinusOneCurve_iff_divisorPairs K hK P).1 minus).2).trans (by decide))
    obtain ⟨r, hr⟩ := minus.2.1
    let e := (projectiveLineIsoProj k).symm ≪≫ r
    have he : e.hom ≫ P.idealSheaf.subschemeι ≫ A.s = projToSpecCoeff k 1 := by
      dsimp only [e, Iso.trans_hom, Iso.symm_hom]
      rw [Category.assoc, hr, ← projectiveLineIsoProj_hom_comp_projToSpecCoeff, Iso.inv_hom_id_assoc]
    let f := e.hom ≫ P.idealSheaf.subschemeι ≫ i
    let H := twistingSheaf (polyGrading k 3) (1 : ℤ)
    letI := Stacks.PicardUFD.isInvertible_twistingSheaf k 3 1
    let invH := isInvertible_pullbackObj f H
    obtain ⟨d, ⟨t⟩⟩ := Stacks.PicardUFD.exists_iso_twistingSheaf k
      ((Scheme.Modules.pullback f).obj H) invH
    have eqd := A.primeDegree_of_projectiveLine_twist K hK i pol P e he d t
    obtain rfl : d = 1 := eqd.symm.trans one
    exact ⟨e, he, ⟨t⟩⟩
  · rintro ⟨e, he, ⟨t⟩⟩
    have one := A.primeDegree_of_projectiveLine_twist K hK i pol P e he 1 t
    have ek : A.divisorPair E K = -1 := by omega
    let r := projectiveLineIsoProj k ≪≫ e
    have hr : r.hom ≫ P.idealSheaf.subschemeι ≫ A.s = projectiveLine k ↘ Spec (.of k) := by
      dsimp only [r, Iso.trans_hom]
      rw [Category.assoc, he, projectiveLineIsoProj_hom_comp_projToSpecCoeff]
    have curve := MMP.Flips.isCurveIn_idealSheaf_of_topologicalKrullDim_eq_two
      A.surface.1.toIsVariety A.surface.2.2 P
    letI : IsIntegral P.idealSheaf.subscheme := curve.1
    have rational : MMP.Mori.IsSmoothRationalCurve A.s P.idealSheaf :=
      ⟨⟨curve, inferInstance, r.hom, hr, inferInstance, MMP.Mori.isBirationalMorphism_of_isIso r.hom⟩,
        r, hr⟩
    have adj := (A.prime_adjunction_projectiveLine_iff K hK P).2.mpr rational
    change A.primeDegree K P + A.primeDegree E P = -2 at adj
    have self := A.divisorPair_single_eq_primeDegree P E
    have mixed := A.divisorPair_single_eq_primeDegree P K
    change A.divisorPair E E = A.primeDegree E P at self
    change A.divisorPair E K = A.primeDegree K P at mixed
    exact (A.isMinusOneCurve_iff_divisorPairs K hK P).2 ⟨by change A.divisorPair E E = -1; omega, ek⟩

end DelPezzo.CastelnuovoSurface
