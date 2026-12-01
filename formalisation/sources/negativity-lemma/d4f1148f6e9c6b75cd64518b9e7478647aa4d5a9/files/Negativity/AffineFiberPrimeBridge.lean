import Negativity.ProjectiveLocalFiberLength

/-! Prime ideals above a target prime are precisely the geometric points
of its fiber, when both source and target are affine opens. -/

noncomputable section

open AlgebraicGeometry

namespace Negativity

universe u

/-- The prime of a source point lies over the prime of a target point
exactly when the morphism sends that source point to the target point. -/
theorem affineChart_under_eq_iff_fiber
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    (U : Y.Opens) (hU : IsAffineOpen U)
    (V : X.Opens) (hV : IsAffineOpen V)
    (hVU : V ≤ f ⁻¹ᵁ U) (x : V) (y : U) :
    letI : Algebra Γ(Y, U) Γ(X, V) := (f.appLE U V hVU).hom.toAlgebra
    (hV.primeIdealOf x).asIdeal.under Γ(Y, U) =
      (hU.primeIdealOf y).asIdeal ↔ f x.1 = y.1 := by
  letI : Algebra Γ(Y, U) Γ(X, V) := (f.appLE U V hVU).hom.toAlgebra
  have hmap := IsAffineOpen.comap_primeIdealOf_appLE U hU V hV hVU x.2
  constructor
  · intro h
    have heq : hU.primeIdealOf ⟨f x.1, hVU x.2⟩ = hU.primeIdealOf y := by
      apply PrimeSpectrum.ext
      have hmap' := congrArg PrimeSpectrum.asIdeal hmap
      exact hmap'.symm.trans (by simpa only [PrimeSpectrum.comap_asIdeal,
        Ideal.under_def, RingHom.algebraMap_toAlgebra] using h)
    have := congrArg hU.fromSpec heq
    simpa [hU.fromSpec_primeIdealOf] using this
  · intro h
    have heq : hU.primeIdealOf ⟨f x.1, hVU x.2⟩ = hU.primeIdealOf y := by
      congr 1
      exact Subtype.ext h
    simpa only [PrimeSpectrum.comap_asIdeal, Ideal.under_def,
      RingHom.algebraMap_toAlgebra] using
      congrArg PrimeSpectrum.asIdeal (hmap.trans heq)

/-- The residue field of a point of an affine open is the ordinary
residue field of its corresponding prime ideal. This equivalence keeps
the section-ring algebra structure. -/
noncomputable def affineOpen_residueFieldAlgEquiv
    (X : Scheme.{u}) (U : X.Opens) (hU : IsAffineOpen U) (x : U) :
    letI : Algebra Γ(X, U) (X.residueField x) :=
      (X.evaluation U x x.2).hom.toAlgebra
    (hU.primeIdealOf x).asIdeal.ResidueField ≃ₐ[Γ(X, U)]
      X.residueField x :=
  letI := X.presheaf.algebra_section_stalk x
  letI : Algebra Γ(X, U) (X.residueField x) :=
    (X.evaluation U x x.2).hom.toAlgebra
  IsLocalRing.ResidueField.mapAlgEquiv
    (affineOpen_localizationEquivStalk X U hU x)

/-- The algebraic residue field at an affine prime and the geometric
residue field at its point have the same degree over any field whose
map into the affine section ring is specified. -/
theorem affineOpen_residueField_finrank_eq
    {k : Type u} [Field k]
    (X : Scheme.{u}) (U : X.Opens) (hU : IsAffineOpen U)
    (x : U) (φ : k →+* Γ(X, U)) :
    let q := (hU.primeIdealOf x).asIdeal
    letI : Algebra k q.ResidueField :=
      ((algebraMap Γ(X, U) q.ResidueField).comp φ).toAlgebra
    letI : Algebra k (X.residueField x) :=
      ((X.evaluation U x x.2).hom.comp φ).toAlgebra
    Module.finrank k q.ResidueField =
      Module.finrank k (X.residueField x) := by
  let q := (hU.primeIdealOf x).asIdeal
  letI : Algebra k q.ResidueField :=
    ((algebraMap Γ(X, U) q.ResidueField).comp φ).toAlgebra
  letI : Algebra k (X.residueField x) :=
    ((X.evaluation U x x.2).hom.comp φ).toAlgebra
  letI : Algebra Γ(X, U) (X.residueField x) :=
    (X.evaluation U x x.2).hom.toAlgebra
  let E := affineOpen_residueFieldAlgEquiv X U hU x
  refine Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl k) E.toRingEquiv ?_
  ext c
  exact (E.commutes (φ c)).symm

/-- A surjection onto a field identifies the residue field at its
kernel with that field. This applies to evaluation at zero on both
standard affine charts of the projective line. -/
noncomputable def residueFieldEquivOfSurjective
    {R k : Type u} [CommRing R] [Field k]
    (f : R →+* k) (hf : Function.Surjective f) :
    letI : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
    (RingHom.ker f).ResidueField ≃+* k := by
  let p := RingHom.ker f
  letI : p.IsPrime := RingHom.ker_isPrime f
  have hcomp : p.primeCompl ≤ (IsUnit.submonoid k).comap f := by
    intro r hr
    change IsUnit (f r)
    apply isUnit_iff_ne_zero.mpr
    intro hz
    exact (Ideal.mem_primeCompl_iff.mp hr) hz
  let g := Ideal.ResidueField.lift p f (le_refl p) hcomp
  apply RingEquiv.ofBijective g
  constructor
  · exact g.injective
  · intro z
    obtain ⟨r, rfl⟩ := hf z
    refine ⟨algebraMap R p.ResidueField r, ?_⟩
    exact Ideal.ResidueField.lift_algebraMap p f (le_refl p) hcomp r

/-- The points of an affine-chart fiber are in bijection with primes lying
over the corresponding target prime. This is the index change needed to
turn algebraic finite-fiber sums into sums over geometric points. -/
noncomputable def affineChart_primesOverEquivFiber
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    (U : Y.Opens) (hU : IsAffineOpen U)
    (V : X.Opens) (hV : IsAffineOpen V)
    (hVU : V ≤ f ⁻¹ᵁ U) (y : U) :
    letI : Algebra Γ(Y, U) Γ(X, V) := (f.appLE U V hVU).hom.toAlgebra
    ((hU.primeIdealOf y).asIdeal.primesOver Γ(X, V)) ≃
      {x : V // f x.1 = y.1} := by
  letI : Algebra Γ(Y, U) Γ(X, V) := (f.appLE U V hVU).hom.toAlgebra
  let p := (hU.primeIdealOf y).asIdeal
  let point : p.primesOver Γ(X, V) → V :=
    fun q => hV.isoSpec.inv ⟨q.1, q.2.1⟩
  have hpoint (q : p.primesOver Γ(X, V)) :
      hV.primeIdealOf (point q) = ⟨q.1, q.2.1⟩ := by
    let z : PrimeSpectrum Γ(X, V) := ⟨q.1, q.2.1⟩
    have hz : hV.isoSpec.hom (hV.isoSpec.inv z) = z := by
      have hw := congrArg (fun g : Spec Γ(X, V) ⟶ Spec Γ(X, V) => g z)
        hV.isoSpec.inv_hom_id
      change hV.isoSpec.hom (hV.isoSpec.inv z) = z at hw
      exact hw
    apply PrimeSpectrum.ext
    simpa only [IsAffineOpen.primeIdealOf, point, z] using
      congrArg PrimeSpectrum.asIdeal hz
  refine {
    toFun := fun q => ⟨point q, ?_⟩
    invFun := fun x => ⟨(hV.primeIdealOf x.1).asIdeal, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · apply (affineChart_under_eq_iff_fiber f U hU V hV hVU (point q) y).mp
    change (hV.primeIdealOf (point q)).asIdeal.under Γ(Y, U) = p
    rw [hpoint q]
    exact (q.2.2.over).symm
  · constructor
    · infer_instance
    · exact ⟨(affineChart_under_eq_iff_fiber f U hU V hV hVU x.1 y).mpr x.2 |>.symm⟩
  · intro q
    apply Subtype.ext
    exact congrArg PrimeSpectrum.asIdeal (hpoint q)
  · intro x
    apply Subtype.ext
    apply hV.isoSpec.hom.injective
    exact hpoint ⟨(hV.primeIdealOf x.1).asIdeal, by
      constructor
      · infer_instance
      · exact ⟨(affineChart_under_eq_iff_fiber f U hU V hV hVU x.1 y).mpr x.2 |>.symm⟩⟩

/-- The algebraic prime used as an index in a finite affine fiber is
exactly the prime of its corresponding geometric source point. -/
theorem affineChart_primesOverEquivFiber_primeIdeal
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    (U : Y.Opens) (hU : IsAffineOpen U)
    (V : X.Opens) (hV : IsAffineOpen V)
    (hVU : V ≤ f ⁻¹ᵁ U) (y : U)
    (q : (letI : Algebra Γ(Y, U) Γ(X, V) :=
      (f.appLE U V hVU).hom.toAlgebra
      (hU.primeIdealOf y).asIdeal.primesOver Γ(X, V))) :
    letI : Algebra Γ(Y, U) Γ(X, V) := (f.appLE U V hVU).hom.toAlgebra
    (hV.primeIdealOf
      (affineChart_primesOverEquivFiber f U hU V hV hVU y q).1).asIdeal = q.1 := by
  letI : Algebra Γ(Y, U) Γ(X, V) := (f.appLE U V hVU).hom.toAlgebra
  let z : PrimeSpectrum Γ(X, V) := ⟨q.1, q.2.1⟩
  have hz : hV.isoSpec.hom (hV.isoSpec.inv z) = z := by
    have hw := congrArg (fun g : Spec Γ(X, V) ⟶ Spec Γ(X, V) => g z)
      hV.isoSpec.inv_hom_id
    change hV.isoSpec.hom (hV.isoSpec.inv z) = z at hw
    exact hw
  change (hV.isoSpec.hom (hV.isoSpec.inv z)).asIdeal = q.1
  exact congrArg PrimeSpectrum.asIdeal hz

theorem affineChart_primesOverEquivFiber_symm_primeIdeal
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    (U : Y.Opens) (hU : IsAffineOpen U)
    (V : X.Opens) (hV : IsAffineOpen V)
    (hVU : V ≤ f ⁻¹ᵁ U) (y : U)
    (x : {x : V // f x.1 = y.1}) :
    letI : Algebra Γ(Y, U) Γ(X, V) := (f.appLE U V hVU).hom.toAlgebra
    ((affineChart_primesOverEquivFiber f U hU V hV hVU y).symm x).1 =
      (hV.primeIdealOf x.1).asIdeal := rfl

end Negativity
