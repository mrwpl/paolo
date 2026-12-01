import Negativity.AffineFiberPrimeBridge

/-! Scalar compatibility between finite-map inertia degrees and degrees
over the residue field of a rational base point. -/

noncomputable section

open AlgebraicGeometry

namespace Negativity

universe u

private local instance {k : Type u} [Field k] : GradedAlgebra (standardGrading k) :=
  MvPolynomial.gradedAlgebra


/-- If evaluation from a section ring onto a field has a section from
that field, the residue-field equivalence carries that section to the
identity. -/
theorem residueFieldEquivOfSurjective_symm_apply_section
    {R k : Type u} [CommRing R] [Field k]
    (φ : k →+* R) (ε : R →+* k)
    (hε : Function.Surjective ε)
    (hsec : ∀ a : k, ε (φ a) = a) (a : k) :
    letI : (RingHom.ker ε).IsPrime := RingHom.ker_isPrime ε
    (residueFieldEquivOfSurjective ε hε).symm a =
      algebraMap R (RingHom.ker ε).ResidueField (φ a) := by
  letI : (RingHom.ker ε).IsPrime := RingHom.ker_isPrime ε
  let E := residueFieldEquivOfSurjective ε hε
  apply E.injective
  rw [E.apply_symm_apply]
  symm
  have hcomp : (RingHom.ker ε).primeCompl ≤
      (IsUnit.submonoid k).comap ε := by
    intro r hr
    change IsUnit (ε r)
    apply isUnit_iff_ne_zero.mpr
    intro hz
    exact (Ideal.mem_primeCompl_iff.mp hr) hz
  change (Ideal.ResidueField.lift (RingHom.ker ε) ε
    (le_refl _) hcomp) (algebraMap R (RingHom.ker ε).ResidueField (φ a)) = a
  rw [Ideal.ResidueField.lift_algebraMap]
  exact hsec a

/-- For a split field-valued evaluation, the inertia degree above its
kernel is the degree of the upper residue field over the original field.
The algebra structure on the upper residue field uses the specified
field map into the lower ring. -/
theorem inertiaDeg_eq_finrank_of_splitFieldEvaluation
    {R S k : Type u} [CommRing R] [CommRing S] [Field k]
    [Algebra R S]
    (φ : k →+* R) (ε : R →+* k)
    (hε : Function.Surjective ε)
    (hsec : ∀ a : k, ε (φ a) = a)
    (q : Ideal S) [q.IsPrime] [q.LiesOver (RingHom.ker ε)] :
    letI : Algebra k q.ResidueField :=
      ((algebraMap R q.ResidueField).comp φ).toAlgebra
    q.inertiaDeg R = Module.finrank k q.ResidueField := by
  let p := RingHom.ker ε
  letI : p.IsPrime := RingHom.ker_isPrime ε
  letI : Algebra k q.ResidueField :=
    ((algebraMap R q.ResidueField).comp φ).toAlgebra
  letI := Localization.AtPrime.algebraOfLiesOver p q
  rw [Ideal.inertiaDeg_eq p]
  let E := residueFieldEquivOfSurjective ε hε
  symm
  refine Algebra.finrank_eq_of_equiv_equiv E.symm (RingEquiv.refl _) ?_
  ext a
  have hsection := residueFieldEquivOfSurjective_symm_apply_section
    φ ε hε hsec a
  have hmap : algebraMap p.ResidueField q.ResidueField
      (algebraMap R p.ResidueField (φ a)) =
      algebraMap R q.ResidueField (φ a) := by
    exact (IsScalarTower.algebraMap_apply R p.ResidueField q.ResidueField (φ a)).symm
  change algebraMap p.ResidueField q.ResidueField (E.symm a) =
    algebraMap R q.ResidueField (φ a)
  rw [hsection]
  exact hmap

/-- The residue-degree weight over the zero evaluation prime in any
polynomial affine chart is the degree over its coefficient field. -/
theorem inertiaDeg_eq_finrank_of_polynomialChart
    {R S k : Type u} [CommRing R] [CommRing S] [Field k]
    [Algebra R S] (e : R ≃+* Polynomial k)
    (q : Ideal S) [q.IsPrime]
    [q.LiesOver
      (RingHom.ker ((Polynomial.evalRingHom (0 : k)).comp e.toRingHom))] :
    let φ : k →+* R := e.symm.toRingHom.comp Polynomial.C
    letI : Algebra k q.ResidueField :=
      ((algebraMap R q.ResidueField).comp φ).toAlgebra
    q.inertiaDeg R = Module.finrank k q.ResidueField := by
  let φ : k →+* R := e.symm.toRingHom.comp Polynomial.C
  let ε : R →+* k := (Polynomial.evalRingHom (0 : k)).comp e.toRingHom
  letI : Algebra k q.ResidueField :=
    ((algebraMap R q.ResidueField).comp φ).toAlgebra
  apply inertiaDeg_eq_finrank_of_splitFieldEvaluation φ ε
  · exact (Polynomial.eval_surjective (0 : k)).comp e.surjective
  · intro a
    simp [φ, ε]

/-- The residue-degree weight at the actual first Proj chart's zero
evaluation prime, for an arbitrary ring map from that chart. -/
theorem projectiveZero_inertiaDeg_eq_finrank
    {k S : Type u} [Field k] [CommRing S]
    (F : Γ(projectiveLine k,
      Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)) →+* S)
    (q : Ideal S) [q.IsPrime]
    (hOver : projectiveZeroIdeal k = q.comap F) :
    let R := Γ(projectiveLine k,
      Proj.basicOpen (standardGrading k) (MvPolynomial.X 0))
    letI : Algebra R S := F.toAlgebra
    let φ : k →+* R :=
      (firstProjectiveChartSectionRingEquiv k).symm.toRingHom.comp Polynomial.C
    letI : Algebra k q.ResidueField :=
      ((algebraMap R q.ResidueField).comp φ).toAlgebra
    q.inertiaDeg R = Module.finrank k q.ResidueField := by
  let R := Γ(projectiveLine k,
    Proj.basicOpen (standardGrading k) (MvPolynomial.X 0))
  letI : Algebra R S := F.toAlgebra
  letI : q.LiesOver
      (RingHom.ker ((Polynomial.evalRingHom (0 : k)).comp
        (firstProjectiveChartSectionRingEquiv k).toRingHom)) := by
    constructor
    simpa only [projectiveZeroIdeal, Ideal.under_def,
      RingHom.algebraMap_toAlgebra] using hOver
  exact inertiaDeg_eq_finrank_of_polynomialChart
    (firstProjectiveChartSectionRingEquiv k) q

/-- The same residue-degree identification at infinity in the actual
second Proj chart. -/
theorem projectiveInfinity_inertiaDeg_eq_finrank
    {k S : Type u} [Field k] [CommRing S]
    (F : Γ(projectiveLine k,
      Proj.basicOpen (standardGrading k) (MvPolynomial.X 1)) →+* S)
    (q : Ideal S) [q.IsPrime]
    (hOver : projectiveInfinityIdeal k = q.comap F) :
    let R := Γ(projectiveLine k,
      Proj.basicOpen (standardGrading k) (MvPolynomial.X 1))
    letI : Algebra R S := F.toAlgebra
    let φ : k →+* R :=
      (secondProjectiveChartSectionRingEquiv k).symm.toRingHom.comp Polynomial.C
    letI : Algebra k q.ResidueField :=
      ((algebraMap R q.ResidueField).comp φ).toAlgebra
    q.inertiaDeg R = Module.finrank k q.ResidueField := by
  let R := Γ(projectiveLine k,
    Proj.basicOpen (standardGrading k) (MvPolynomial.X 1))
  letI : Algebra R S := F.toAlgebra
  letI : q.LiesOver
      (RingHom.ker ((Polynomial.evalRingHom (0 : k)).comp
        (secondProjectiveChartSectionRingEquiv k).toRingHom)) := by
    constructor
    simpa only [projectiveInfinityIdeal, Ideal.under_def,
      RingHom.algebraMap_toAlgebra] using hOver
  exact inertiaDeg_eq_finrank_of_polynomialChart
    (secondProjectiveChartSectionRingEquiv k) q

end Negativity
