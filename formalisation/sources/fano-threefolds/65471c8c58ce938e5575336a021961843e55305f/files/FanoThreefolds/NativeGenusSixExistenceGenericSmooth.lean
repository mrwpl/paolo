import MMP.AlgebraicGeometry.Morphisms.GenericSmoothness
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.RelativeDimensionLocal

open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
namespace FanoThreefolds.PanelE.GenusSix.Existence

/-- Compare the two smooth structure maps on each relative dimension stratum.
No dominance or nonemptiness of the individual affine chart is needed. -/
theorem smoothThree_of_composite {X Y S : Scheme.{u}} (N : ℕ) (p : X ⟶ Y) (g : Y ⟶ S)
    [Smooth p] [SmoothOfRelativeDimension N g]
    [SmoothOfRelativeDimension (N + 3) (p ≫ g)] :
    SmoothOfRelativeDimension 3 p := by
  refine Stacks.Smooth.smoothOfRelativeDimension_of_fiberDimensionAt_eq p 3 fun x => ?_
  let cm := isCohenMacaulay_fiber_of_smooth p
  let d := relativeDimensionFunction p cm x
  let W := relativeDimensionOpen p cm d
  have hx : x ∈ W := (mem_relativeDimensionOpen p cm d x).2 rfl
  have pd : SmoothOfRelativeDimension d (W.ι ≫ p) :=
    smoothOfRelativeDimension_relativeDimensionOpen p d
  have a : SmoothOfRelativeDimension (d + N) ((W.ι ≫ p) ≫ g) := inferInstance
  rw [Category.assoc] at a
  have b : SmoothOfRelativeDimension (0 + (N + 3)) (W.ι ≫ p ≫ g) := inferInstance
  have eqn := SmoothOfRelativeDimension.eq_of_smoothOfRelativeDimension
    (n := d + N) (m := 0 + (N + 3)) (W.ι ≫ p ≫ g) ⟨x,hx⟩
  have three : d = 3 := by omega
  have p3 : SmoothOfRelativeDimension 3 (W.ι ≫ p) := three ▸ pd
  exact fiberDimensionAt_eq_of_smoothOfRelativeDimension_ι (n := 3) p (U := W) ⟨x,hx⟩

/-- The dense smooth open for a map between smooth integral schemes of
dimensions differing by three, with relative dimension fixed on that open. -/
theorem denseSmoothThree {k : Type u} [Field k] [CharZero k] {V T : Scheme.{u}}
    [V.Over (Spec (.of k))] [T.Over (Spec (.of k))] [IsIntegral V] [IsIntegral T]
    [QuasiCompact (V ↘ Spec (.of k))] [QuasiCompact (T ↘ Spec (.of k))]
    (N : ℕ) [SmoothOfRelativeDimension (N + 3) (V ↘ Spec (.of k))]
    [SmoothOfRelativeDimension N (T ↘ Spec (.of k))]
    (p : V ⟶ T) [p.IsOver (Spec (.of k))] :
    ∃ U : T.Opens, Dense (U : Set T) ∧ SmoothOfRelativeDimension 3 (p ∣_ U) := by
  let S := Spec (.of k)
  have sv : Smooth (V ↘ S) := SmoothOfRelativeDimension.smooth (N + 3) _
  have st : Smooth (T ↘ S) := SmoothOfRelativeDimension.smooth N _
  obtain ⟨U, dense, _, hp, _⟩ := MMP.exists_dense_smooth_restrict_of_smooth (K := k) p
  have target : SmoothOfRelativeDimension N (U.ι ≫ (T ↘ S)) := by
    have h : SmoothOfRelativeDimension (0 + N) (U.ι ≫ (T ↘ S)) := inferInstance
    rwa [Nat.zero_add] at h
  have source : SmoothOfRelativeDimension (N + 3) ((p ∣_ U) ≫ U.ι ≫ (T ↘ S)) := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, comp_over]
    have h : SmoothOfRelativeDimension (0 + (N + 3)) ((p ⁻¹ᵁ U).ι ≫ (V ↘ S)) :=
      inferInstance
    rwa [Nat.zero_add] at h
  exact ⟨U, dense, smoothThree_of_composite N (p ∣_ U) (U.ι ≫ (T ↘ S))⟩

theorem polynomialSpecDimension {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    (N : ℕ) (e : A ≃ₐ[k] MvPolynomial (Fin N) k) :
    SmoothOfRelativeDimension N (Spec.map (CommRingCat.ofHom (algebraMap k A))) := by
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension N)]
  apply RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso
  change (algebraMap k A).IsStandardSmoothOfRelativeDimension N
  rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv N e.symm

/-- The original affine parameter projection is retained. The polynomial
equivalences certify only integrality and the absolute dimensions over k. -/
theorem polynomialDenseSmoothThree {k A B : Type u} [Field k] [CharZero k]
    [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] (N : ℕ)
    (eA : A ≃ₐ[k] MvPolynomial (Fin N) k) (eB : B ≃ₐ[k] MvPolynomial (Fin (N + 3)) k)
    (f : A →ₐ[k] B) :
    ∃ U : (Spec (.of A)).Opens, Dense (U : Set (Spec (.of A))) ∧
      SmoothOfRelativeDimension 3 (Spec.map (CommRingCat.ofHom f.toRingHom) ∣_ U) := by
  letI : IsDomain A := Function.Injective.isDomain eA.toRingEquiv.toRingHom eA.injective
  letI : IsDomain B := Function.Injective.isDomain eB.toRingEquiv.toRingHom eB.injective
  let V := Spec (.of B)
  let T := Spec (.of A)
  let S := Spec (.of k)
  letI : V.Over S := ⟨Spec.map (CommRingCat.ofHom (algebraMap k B))⟩
  letI : T.Over S := ⟨Spec.map (CommRingCat.ofHom (algebraMap k A))⟩
  let p : V ⟶ T := Spec.map (CommRingCat.ofHom f.toRingHom)
  letI : p.IsOver S := ⟨by
    change Spec.map (CommRingCat.ofHom f.toRingHom) ≫ Spec.map (CommRingCat.ofHom
      (algebraMap k A)) = Spec.map (CommRingCat.ofHom (algebraMap k B))
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    ext c
    exact f.commutes c⟩
  letI : SmoothOfRelativeDimension (N + 3) (V ↘ S) := polynomialSpecDimension _ eB
  letI : SmoothOfRelativeDimension N (T ↘ S) := polynomialSpecDimension _ eA
  letI : QuasiCompact (V ↘ S) := inferInstanceAs (QuasiCompact (Spec.map
    (CommRingCat.ofHom (algebraMap k B))))
  letI : QuasiCompact (T ↘ S) := inferInstanceAs (QuasiCompact (Spec.map
    (CommRingCat.ofHom (algebraMap k A))))
  exact denseSmoothThree (k := k) N p

end FanoThreefolds.PanelE.GenusSix.Existence
