import FanoThreefolds.PanelEPointProjAtlasCoefficients

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MvPolynomial
open Stacks.ProjectiveChart Stacks.HomogeneousIdeal
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (val_chartFraction_apply)

namespace FanoThreefolds.PanelE.PointProjAtlas

universe u v

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
attribute [local instance_reducible] ProjectiveSpectrum.top

variable {k : Type u} [Field k] {n : ℕ} {Z : Scheme.{u}}
  (j : Z ⟶ AlgebraicGeometry.Proj (polyGrading k n))

abbrev intersectChart (a b : Fin (n+1)) := subschemeChart j a ⊓ subschemeChart j b
abbrev leftRes (a b : Fin (n+1)) : Γ(Z,subschemeChart j a) →+* Γ(Z,intersectChart j a b) :=
  (Z.presheaf.map (homOfLE (inf_le_left : intersectChart j a b ≤ subschemeChart j a)).op).hom
abbrev rightRes (a b : Fin (n+1)) : Γ(Z,subschemeChart j b) →+* Γ(Z,intersectChart j a b) :=
  (Z.presheaf.map (homOfLE (inf_le_right : intersectChart j a b ≤ subschemeChart j b)).op).hom

private abbrev std (k : Type u) [Field k] {n : ℕ} (a : Fin (n+1)) :=
  Proj.basicOpen (polyGrading k n) (MvPolynomial.X a)
private abbrev ambient (k : Type u) [Field k] {n : ℕ} (a b : Fin (n+1)) :=
  sectionsChartEquiv k a (dehomCoeff k a (MvPolynomial.X b))
private abbrev res {Y : Scheme.{u}} {V U : Y.Opens} (h : V ≤ U) := (Y.presheaf.map (homOfLE h).op).hom

private theorem ambient_val (a b : Fin (n+1)) (x : std k a) :
    ((ambient k a b).1 x).val = Localization.mk (MvPolynomial.X b) ⟨MvPolynomial.X a,x.2⟩ := by
  let G := polyGrading k n
  letI : x.1.asHomogeneousIdeal.toIdeal.IsPrime := x.1.isPrime
  have hb₁ : MvPolynomial.X b ∈ G 1 := X_mem_degree_one k b
  have hb : MvPolynomial.X b ∈ G (1 • 1) := by simpa only [one_smul] using hb₁
  have hsec := congrArg (fun s : Γ(AlgebraicGeometry.Proj G,std k a) => (s.1 x).val)
    (sectionsChartEquiv_dehomCoeff k a 1 (MvPolynomial.X b) hb)
  have hval := val_chartFraction_apply G (X_mem_degree_one k a) 1 ⟨MvPolynomial.X b,hb⟩ x
  exact (hsec.trans hval).trans
    (congrArg (fun z : x.1.asHomogeneousIdeal.toIdeal.primeCompl => Localization.mk (MvPolynomial.X b) z)
      (Subtype.ext (pow_one (MvPolynomial.X a))))

private theorem ambient_transition (a b c : Fin (n+1)) :
    let U := std k a ⊓ std k b
    res (inf_le_right : U ≤ std k b) (ambient k b c) *
      res (inf_le_left : U ≤ std k a) (ambient k a b) =
    res (inf_le_left : U ≤ std k a) (ambient k a c) := by
  intro U
  apply Subtype.ext
  funext x
  apply HomogeneousLocalization.val_injective _
  change ((ambient k b c).1 ⟨x.1,x.2.2⟩ * (ambient k a b).1 ⟨x.1,x.2.1⟩).val =
    ((ambient k a c).1 ⟨x.1,x.2.1⟩).val
  rw [HomogeneousLocalization.val_mul]
  let xa : std k a := ⟨x.1,x.2.1⟩
  let xb : std k b := ⟨x.1,x.2.2⟩
  have bc := ambient_val (k := k) b c xb
  have ab := ambient_val (k := k) a b xa
  have ac := ambient_val (k := k) a c xa
  refine (congrArg₂ (· * ·) bc ab).trans (Eq.trans ?_ ac.symm)
  rw [Localization.mk_mul]
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  change (MvPolynomial.X a : MvPolynomial (Fin (n+1)) k) * (X c * X b) = (X b * X a) * X c
  let xaPoly : MvPolynomial (Fin (n+1)) k := X a
  let xbPoly : MvPolynomial (Fin (n+1)) k := X b
  let xcPoly : MvPolynomial (Fin (n+1)) k := X c
  calc
    xaPoly * (xcPoly * xbPoly) = xaPoly * (xbPoly * xcPoly) :=
      congrArg (fun p : MvPolynomial (Fin (n+1)) k => xaPoly * p) (mul_comm xcPoly xbPoly)
    _ = (xaPoly * xbPoly) * xcPoly := (mul_assoc xaPoly xbPoly xcPoly).symm
    _ = (xbPoly * xaPoly) * xcPoly :=
      congrArg (fun p : MvPolynomial (Fin (n+1)) k => p * xcPoly) (mul_comm xaPoly xbPoly)

private theorem res_ambient (a b : Fin (n+1)) {U : (AlgebraicGeometry.Proj (polyGrading k n)).Opens}
    (h : U ≤ std k a) :
    res (show j ⁻¹ᵁ U ≤ subschemeChart j a from (TopologicalSpace.Opens.map _).monotone h)
      (coordRatio j a b) = (j.app U).hom (res h (ambient k a b)) :=
  (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (j.naturality (homOfLE h).op)) _).symm

/-- `X_c/X_b · X_b/X_a = X_c/X_a` on the actual overlap, even when the numerator
is zero on a component. -/
theorem ratio_transition (a b c : Fin (n+1)) :
    rightRes j a b (coordRatio j b c) * leftRes j a b (coordRatio j a b) =
      leftRes j a b (coordRatio j a c) := by
  let U := std k a ⊓ std k b
  calc
    _ = (j.app U).hom (res inf_le_right (ambient k b c) * res inf_le_left (ambient k a b)) :=
      (congrArg₂ (· * ·) (res_ambient j b c (U := U) inf_le_right)
        (res_ambient j a b (U := U) inf_le_left)).trans (map_mul _ _ _).symm
    _ = _ := (congrArg (j.app U).hom (ambient_transition (k := k) a b c)).trans
      (res_ambient j a c (U := U) inf_le_left).symm

theorem constant_transition (a b : Fin (n+1)) (t : k) :
    rightRes j a b (chartPresentation j b (MvPolynomial.C t)) =
      leftRes j a b (chartPresentation j a (MvPolynomial.C t)) := by
  let s := j ≫ projToSpecCoeff k n
  let c := (Scheme.ΓSpecIso (.of k)).inv.hom t
  rw [chartPresentation_C, chartPresentation_C]
  exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (s.appLE_map (le_top : subschemeChart j b ≤ _) (homOfLE inf_le_right).op)) c).trans
    (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (s.appLE_map (le_top : subschemeChart j a ≤ _) (homOfLE inf_le_left).op)) c).symm

theorem ratio_isUnit [IsClosedImmersion j] (a b : Fin (n+1)) :
    IsUnit (leftRes j a b (coordRatio j a b)) := by
  letI := (leftRes j a b).toAlgebra
  letI : IsLocalization.Away (coordRatio j a b) Γ(Z,intersectChart j a b) :=
    (overlap_localizations j a b).1
  exact IsLocalization.Away.algebraMap_isUnit (coordRatio j a b)

section DifferentFields
variable {K : Type v} [Field K] [Algebra k K] {m : ℕ}
  (d : Fin m → ℕ) (F : ∀ a, polyGrading k n (d a))

private theorem transport_ratio {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {x y z : R} {x' y' z' : S} (unit : IsUnit y') (lower : x * y = z)
    (upper : x' * y' = z') (den : f y = y') (num : f z = z') : f x = x' := by
  apply unit.mul_right_cancel
  calc
    f x * y' = f x * f y := congrArg (fun t : S => f x * t) den.symm
    _ = f (x * y) := (map_mul f x y).symm
    _ = f z := congrArg f lower
    _ = z' := num
    _ = x' * y' := upper.symm

set_option maxHeartbeats 450000 in
/-- A coefficient map on the overlap already commuting with restriction from the first
chart necessarily commutes with restriction from the second. Generators on the second
chart are ratios, and the denominator is a unit on the actual overlap. -/
theorem right_square_of_left (a b : Fin (n+1)) :
    let j := quotientInclusion (equationsIdeal d F)
    let G := extendForms d F (algebraMap k K)
    let i := quotientInclusion (equationsIdeal d G)
    ∀ (f : Γ(AlgebraicGeometry.Proj (quotientGrading (equationsIdeal d F)),intersectChart j a b) →+*
      Γ(AlgebraicGeometry.Proj (quotientGrading (equationsIdeal d G)),intersectChart i a b)),
      (∀ x, f (leftRes j a b x) = leftRes i a b (chartCoeffMap d F K a x)) →
      ∀ x, f (rightRes j a b x) = rightRes i a b (chartCoeffMap d F K b x) := by
  intro j G i f left x
  have leftRatio (c : Fin (n+1)) : f (leftRes j a b (coordRatio j a c)) =
      leftRes i a b (coordRatio i a c) :=
    (left (coordRatio j a c)).trans (congrArg (fun t : chartSections d G a => leftRes i a b t)
      (chartCoeffMap_ratio d F K a c))
  have hrat (c : Fin (n+1)) : f (rightRes j a b (coordRatio j b c)) =
      rightRes i a b (coordRatio i b c) :=
    transport_ratio f (ratio_isUnit i a b) (ratio_transition j a b c)
      (ratio_transition i a b c) (leftRatio b) (leftRatio c)
  have coeff (t : Fin (n+1)) (z : k) : chartCoeffMap d F K t (chartPresentation j t (C z)) =
      chartPresentation i t (C (algebraMap k K z)) :=
    (chartCoeffMap_presentation d F K t (C z)).trans
      (congrArg (fun p : MvPolynomial (Fin n) K => sourcePresentation d G t p)
        (MvPolynomial.map_C (algebraMap k K) z))
  obtain ⟨p,rfl⟩ := chartPresentation_surjective j b x
  have sq : (f.comp (rightRes j a b)).comp (sourcePresentation d F b) =
      ((rightRes i a b).comp (chartCoeffMap d F K b)).comp (sourcePresentation d F b) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      change f (rightRes j a b (chartPresentation j b (C z))) =
        rightRes i a b (chartCoeffMap d F K b (chartPresentation j b (C z)))
      calc
        _ = f (leftRes j a b (chartPresentation j a (C z))) := congrArg f (constant_transition j a b z)
        _ = leftRes i a b (chartCoeffMap d F K a (chartPresentation j a (C z))) := left _
        _ = leftRes i a b (chartPresentation i a (C (algebraMap k K z))) :=
          congrArg (fun t : chartSections d G a => leftRes i a b t) (coeff a z)
        _ = rightRes i a b (chartPresentation i b (C (algebraMap k K z))) :=
          (constant_transition i a b (algebraMap k K z)).symm
        _ = _ := congrArg (fun t : chartSections d G b => rightRes i a b t) (coeff b z).symm
    · intro l
      have eqn := hrat (b.succAbove l)
      change f (rightRes j a b (sourcePresentation d F b (X l))) =
        rightRes i a b (chartCoeffMap d F K b (sourcePresentation d F b (X l)))
      rw [chartCoeffMap_presentation, MvPolynomial.map_X]
      simpa only [coordRatio, dehomCoeff_X_succAbove] using eqn
  exact DFunLike.congr_fun sq p
end DifferentFields

end FanoThreefolds.PanelE.PointProjAtlas
