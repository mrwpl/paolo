import DelPezzo.CastelnuovoMarkedSpecialization
import DelPezzo.CastelnuovoIncidenceRuling

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace DelPezzo

noncomputable section

/-- The actual point of a coefficient scheme with values in a field extension. -/
def polynomialCoefficientPoint {k K : Type u} [Field k] [Field K] [Algebra k K]
    {n : ℕ} (a : Fin n → K) : Spec (.of K) ⟶ Spec (.of (MvPolynomial (Fin n) k)) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.aeval a).toRingHom)

/-- A scheme-valued field point of affine coefficient space determines both its scalar
map and its tuple of polynomial coordinates. -/
theorem exists_polynomialCoefficientPoint {k K : Type u} [Field k] [Field K] {n : ℕ}
    (v : Spec (.of K) ⟶ Spec (.of (MvPolynomial (Fin n) k))) :
    ∃ (A : Algebra k K), letI := A
      ∃ x : Fin n → K, v = polynomialCoefficientPoint x := by
  let r := (Spec.preimage v).hom
  letI A : Algebra k K := (r.comp MvPolynomial.C).toAlgebra
  let e : MvPolynomial (Fin n) k →ₐ[k] K := { toRingHom := r, commutes' := fun _ => rfl }
  refine ⟨A, e ∘ MvPolynomial.X, ?_⟩
  have hs : Spec.map (CommRingCat.ofHom e.toRingHom) = v := Spec.map_preimage _
  exact hs.symm.trans (congrArg (fun h : MvPolynomial (Fin n) k →ₐ[k] K =>
    Spec.map (CommRingCat.ofHom h.toRingHom)) (MvPolynomial.aeval_unique e))

/-- Under a polynomial marking, each coefficient of the image is its defining
polynomial evaluated at the marked tuple. -/
theorem polynomialCoefficientPoint_comp_coordinateMap {k K : Type u} [Field k] [Field K]
    [Algebra k K] {n m : ℕ} (φ : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin m) k)
    (x : Fin m → K) :
    polynomialCoefficientPoint x ≫ Spec.map (CommRingCat.ofHom φ.toRingHom) =
      polynomialCoefficientPoint (fun i => MvPolynomial.aeval x (φ (MvPolynomial.X i))) := by
  unfold polynomialCoefficientPoint
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun h : MvPolynomial (Fin n) k →ₐ[k] K => Spec.map (CommRingCat.ofHom h.toRingHom))
    (MvPolynomial.aeval_unique ((MvPolynomial.aeval x).comp φ))

/-- Specialization along a dominant polynomial marking on the smooth proper locus.
The marked fibre can be presented by any cartesian model over its actual coordinate
field, and the specified smooth member can be presented by any cartesian model over k. -/
theorem hasEulerLineBundle_of_dominant_polynomialMarking {P : ℤ → ℤ → Prop}
    {k : Type u} [Field k] [IsAlgClosed k] {n m : ℕ}
    (φ : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin m) k)
    (hφ : IsDominant (Spec.map (CommRingCat.ofHom φ.toRingHom)))
    {Z X : Scheme.{u}} (f : Z ⟶ Spec (.of (MvPolynomial (Fin n) k)))
    (a : Fin n → k) (U : (Spec (.of (MvPolynomial (Fin n) k))).Opens)
    (ha : (Spec.map (CommRingCat.ofHom (MvPolynomial.eval a))) (IsLocalRing.closedPoint k) ∈ U)
    [Smooth (f ∣_ U)] [IsProper (f ∣_ U)]
    (i : X ⟶ Z) (s : X ⟶ Spec (.of k))
    (hi : IsPullback i s f (Spec.map (CommRingCat.ofHom (MvPolynomial.eval a))))
    (hmarked : ∀ (K : Type u) [Field K] [Algebra k K] (x : Fin m → K),
      let v := polynomialCoefficientPoint (fun j => MvPolynomial.aeval x (φ (MvPolynomial.X j)))
      v (IsLocalRing.closedPoint K) ∈ U →
        ∃ (T : Scheme.{u}) (j : T ⟶ Z) (t : T ⟶ Spec (.of K)), IsPullback j t f v ∧
          HasEulerLineBundle P t) :
    HasEulerLineBundle P s := by
  let R := MvPolynomial (Fin n) k
  let C := MvPolynomial (Fin m) k
  let b := Spec.map (CommRingCat.ofHom (MvPolynomial.eval a))
  let base := Spec.map (CommRingCat.ofHom (MvPolynomial.C : k →+* R))
  let q := Spec.map (CommRingCat.ofHom φ.toRingHom)
  have hb : b ≫ base = 𝟙 _ := by
    have h : (MvPolynomial.eval a).comp (MvPolynomial.C : k →+* R) = RingHom.id k :=
      RingHom.ext fun x => MvPolynomial.eval_C x
    change Spec.map (CommRingCat.ofHom (MvPolynomial.eval a)) ≫ Spec.map _ = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, h]
    exact Spec.map_id _
  letI : LocallyOfFiniteType q := by
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap k R)
    have h : φ.toRingHom.comp (algebraMap k R) = algebraMap k C := RingHom.ext φ.commutes
    exact (congrArg RingHom.FiniteType h).mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  letI : QuasiCompact q := inferInstanceAs (QuasiCompact (Spec.map (CommRingCat.ofHom φ.toRingHom)))
  letI : LocallyOfFiniteType (q ∣_ U) := MorphismProperty.of_isPullback (P := @LocallyOfFiniteType)
    (isPullback_morphismRestrict q U).flip (inferInstance : LocallyOfFiniteType q)
  letI : QuasiCompact (q ∣_ U) := MorphismProperty.of_isPullback (P := @QuasiCompact)
    (isPullback_morphismRestrict q U).flip (inferInstance : QuasiCompact q)
  letI : IsDominant (q ∣_ U) := IsZariskiLocalAtTarget.restrict hφ U
  letI : IsLocallyNoetherian U.toScheme := LocallyOfFiniteType.isLocallyNoetherian U.ι
  obtain ⟨bU, iU, hbU, _, hiU⟩ := exists_isPullback_member_restrict f b s i hi U ha
  have hbase : bU ≫ U.ι ≫ base = 𝟙 _ := by rw [← Category.assoc, hbU, hb]
  refine hasEulerLineBundle_of_mem_closure_marking (U.ι ≫ base) (f ∣_ U) (q ∣_ U)
    bU hbase ((q ∣_ U).denseRange _) iU s hiU ?_
  intro K _ v Y j g hpb
  let v' := v ≫ (q ⁻¹ᵁ U).ι
  obtain ⟨A, x, hx⟩ := exists_polynomialCoefficientPoint v'
  letI : Algebra k K := A
  let w := polynomialCoefficientPoint (k := k) (fun l => MvPolynomial.aeval x (φ (MvPolynomial.X l)))
  have hw : (v ≫ (q ∣_ U)) ≫ U.ι = w := by
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc]
    exact (congrArg (· ≫ q) hx).trans (polynomialCoefficientPoint_comp_coordinateMap φ x)
  have hwU : w (IsLocalRing.closedPoint K) ∈ U := by
    have hU : ((v ≫ (q ∣_ U)) ≫ U.ι) (IsLocalRing.closedPoint K) ∈ U :=
      ((v ≫ (q ∣_ U)) (IsLocalRing.closedPoint K)).2
    exact (congrArg (fun a : Spec (.of K) ⟶ Spec (.of R) => a (IsLocalRing.closedPoint K) ∈ U) hw).mp hU
  obtain ⟨V, jV, t, ht, hEuler⟩ := hmarked K x hwU
  have hfull : IsPullback (j ≫ (f ⁻¹ᵁ U).ι) g f w := by
    rw [← hw]
    exact hpb.paste_horiz (isPullback_morphismRestrict f U).flip
  let e := hfull.isoIsPullback _ _ ht
  have he : e.hom ≫ t = g := hfull.isoIsPullback_hom_snd _ _ ht
  exact hasEulerLineBundle_of_iso g t e he hEuler

end

end DelPezzo
