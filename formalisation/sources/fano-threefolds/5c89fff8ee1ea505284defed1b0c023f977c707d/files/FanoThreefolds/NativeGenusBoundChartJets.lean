import FanoThreefolds.PanelEProjectionConeVertex
import FanoThreefolds.PanelEExtensionAcrossFibre

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u
namespace FanoThreefolds.PanelE.GenusBound.Point

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem regularRationalJetRank {k B : Type*} [Field k] [CommRing B] [Algebra k B]
    (J : Ideal B) [J.IsMaximal] (e : (B ⧸ J) ≃ₐ[k] k)
    (R : Type*) [CommRing R] [IsLocalRing R] [Algebra B R] [IsLocalization.AtPrime R J]
    [Algebra k R] [IsScalarTower k B R] [IsNoetherianRing R] [IsRegularLocalRing R]
    (n : ℕ) (dim : ringKrullDim R = (n : WithBot ℕ∞)) :
    Module.finrank k (B ⧸ J ^ 2) = n + 1 := by
  let ek : k ≃ₐ[k] ResidueField R := e.symm.trans
    ((IsLocalization.AtPrime.equivQuotMaximalIdeal J R).restrictScalars k)
  have res : Module.finrank k (ResidueField R) = 1 := by
    rw [← ek.toLinearEquiv.finrank_eq,Module.finrank_self]
  letI : Module.Finite k (ResidueField R) := Module.Finite.equiv ek.toLinearEquiv
  have cot : Module.finrank k (CotangentSpace R) = n := by
    have mul := Module.finrank_mul_finrank k (ResidueField R) (CotangentSpace R)
    rw [res,one_mul] at mul
    rw [← mul]
    have reg := ((IsRegularLocalRing.iff_finrank_cotangentSpace R).mp inferInstance).trans dim
    exact_mod_cast reg
  have e2 := (IsLocalization.AtPrime.equivQuotMaximalIdealPow J R 2).restrictScalars k
  rw [e2.toLinearEquiv.finrank_eq,
    Stacks.LocalRing.MaximalIdealSq.finrank_quotient_maximalIdeal_sq k R,cot,res]

variable {k : Type u} [Field k] {X Y : Scheme.{u}} {m n : ℕ}

private theorem marked_quotient {A : Type u} [CommRing A] [Algebra k A]
    (x : Fin m → A) (span : Algebra.adjoin k (Set.range x) = ⊤)
    (P : PrimeSpectrum A) (hx : ∀ i, x i ∈ P.asIdeal)
    (z : A →ₐ[k] k) (zero : ∀ i, z (x i) = 0) :
    P.asIdeal = RingHom.ker z.toRingHom := by
  letI : P.asIdeal.IsPrime := P.isPrime
  let π := Ideal.Quotient.mkₐ k P.asIdeal
  let g := Algebra.ofId k (A ⧸ P.asIdeal)
  have eq : π = g.comp z := by
    apply AlgHom.ext_of_adjoin_eq_top span
    rintro _ ⟨i,rfl⟩
    change Ideal.Quotient.mk P.asIdeal (x i) = g (z (x i))
    rw [zero,map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hx i)
  ext t
  change t ∈ P.asIdeal ↔ z t = 0
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  change π t = 0 ↔ z t = 0
  rw [eq]
  change g (z t) = 0 ↔ z t = 0
  exact ⟨fun h => g.injective (h.trans (map_zero g).symm), fun h => by rw [h,map_zero]⟩

/-- The marked rational point contains every centred generator. -/
theorem chart_coordinate_mem (U : Y.Opens) (aff : IsAffineOpen U)
    (p : Spec (.of k) ⟶ Y) (inside : ⊤ ≤ p ⁻¹ᵁ U)
    (a : Γ(Y,U)) (zero : (p.appLE U ⊤ inside ≫ (Scheme.ΓSpecIso (.of k)).hom).hom a = 0) :
    a ∈ (aff.primeIdealOf ⟨p (closedPoint k),inside trivial⟩).asIdeal := by
  have van : (p.appLE U ⊤ inside).hom a = 0 := by
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).hom).1
    exact zero.trans (map_zero (Scheme.ΓSpecIso (.of k)).hom.hom).symm
  have eq := IsAffineOpen.comap_primeIdealOf_appLE (f := p) (x := closedPoint k)
    U aff ⊤ (isAffineOpen_top _) inside (by trivial)
  rw [← eq]
  let Q := (isAffineOpen_top (Spec (.of k))).primeIdealOf ⟨closedPoint k,trivial⟩
  change (p.appLE U ⊤ inside).hom a ∈ Q.asIdeal
  rw [van]
  exact Ideal.zero_mem _

set_option maxHeartbeats 450000 in
private theorem affine_jet_rank [IsIntegral X] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (dim : topologicalKrullDim X = (n : WithBot ℕ∞)) (V : X.Opens) (aff : IsAffineOpen V)
    [Algebra k Γ(X,V)] (z : Γ(X,V) →ₐ[k] k) (u : V)
    (eq : (aff.primeIdealOf u).asIdeal = RingHom.ker z.toRingHom)
    (closed : IsClosed ({u.1} : Set X)) (reg : IsRegularLocalRing (X.presheaf.stalk u.1)) :
    Module.finrank k (Γ(X,V) ⧸ RingHom.ker z.toRingHom ^ 2) = n + 1 := by
  let B : Type u := Γ(X,V)
  let J := (aff.primeIdealOf u).asIdeal
  let R : Type u := X.presheaf.stalk u.1
  letI : J.IsPrime := (aff.primeIdealOf u).isPrime
  letI : J.IsMaximal := aff.primeIdealOf_isMaximal_of_isClosed u closed
  letI := X.presheaf.algebra_section_stalk u
  letI : IsLocalization.AtPrime R J := aff.isLocalization_stalk u
  letI : Algebra k R := ((algebraMap B R).comp (algebraMap k B)).toAlgebra
  letI : IsScalarTower k B R := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : IsNoetherianRing R := inferInstanceAs (IsNoetherianRing (X.presheaf.stalk u.1))
  letI : IsRegularLocalRing R := reg
  have dx : topologicalKrullDimAt X u.1 = (n : WithBot ℕ∞) :=
    (topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X s u.1).symm.trans dim
  have rd : ringKrullDim R = (n : WithBot ℕ∞) :=
    (topologicalKrullDimAt_eq_krullDimOfRing_stalk k X s u.1 closed).symm.trans dx
  have sur : Function.Surjective z := fun c => ⟨algebraMap k B c,z.commutes c⟩
  let e : (B ⧸ J) ≃ₐ[k] k :=
    (Ideal.quotientEquivAlgOfEq k eq).trans (Ideal.quotientKerAlgEquivOfSurjective sur)
  rw [← eq]
  exact regularRationalJetRank J e R n rd

set_option maxHeartbeats 550000 in
/-- The first jet of any rational lift above a marked point is computed in
the actual regular stalk of the finite source. The source need only be
regular above this point. -/
theorem chart_jets [IsIntegral X] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (dim : topologicalKrullDim X = (n : WithBot ℕ∞))
    (f : X ⟶ Y) [IsFinite f] (U : Y.Opens) (aff : IsAffineOpen U)
    [Algebra k Γ(Y,U)] [Algebra k Γ(X,f ⁻¹ᵁ U)]
    (compat : ∀ c : k, (f.app U).hom (algebraMap k Γ(Y,U) c) = algebraMap k Γ(X,f ⁻¹ᵁ U) c)
    (x : Fin m → Γ(Y,U)) (span : Algebra.adjoin k (Set.range x) = ⊤)
    (y : U) (closed : IsClosed ({y.1} : Set Y)) (hx : ∀ i, x i ∈ (aff.primeIdealOf y).asIdeal)
    (reg : ∀ a : X, f a = y.1 → IsRegularLocalRing (X.presheaf.stalk a))
    (z : Γ(X,f ⁻¹ᵁ U) →ₐ[k] k) (zero : ∀ i, z ((f.app U).hom (x i)) = 0) :
    Module.finrank k (Γ(X,f ⁻¹ᵁ U) ⧸ RingHom.ker z.toRingHom ^ 2) = n + 1 := by
  let V := f ⁻¹ᵁ U
  let hV : IsAffineOpen V := aff.preimage f
  let g : Γ(Y,U) →ₐ[k] Γ(X,V) := { (f.app U).hom with commutes' := compat }
  let J := RingHom.ker z.toRingHom
  letI : J.IsMaximal := RingHom.ker_isMaximal_of_surjective z.toRingHom
    (fun c => ⟨algebraMap k Γ(X,V) c,z.commutes c⟩)
  let P : PrimeSpectrum Γ(X,V) := ⟨J,inferInstance⟩
  obtain ⟨a,ha⟩ := hV.isoSpec.hom.surjective P
  have hp : hV.primeIdealOf a = P := ha
  have same : f a.1 = y.1 := by
    have cmp : (hV.primeIdealOf a).comap (f.app U).hom = aff.primeIdealOf ⟨f a.1,a.2⟩ := by
      have mk : (a : V) = ⟨a.1,a.2⟩ := Subtype.ext rfl
      refine (congrArg (fun w : V => (hV.primeIdealOf w).comap (f.app U).hom) mk).trans ?_
      simpa only [V,Scheme.Hom.appLE_eq_app] using
        IsAffineOpen.comap_primeIdealOf_appLE (f := f) (x := a.1) U aff V hV le_rfl a.2
    have eq : aff.primeIdealOf ⟨f a.1,a.2⟩ = aff.primeIdealOf y := by
      rw [← cmp,hp]
      exact PrimeSpectrum.ext (marked_quotient x span _ hx (z.comp g) zero).symm
    exact (aff.fromSpec_primeIdealOf ⟨f a.1,a.2⟩).symm.trans
      ((congrArg aff.fromSpec eq).trans (aff.fromSpec_primeIdealOf y))
  exact affine_jet_rank s dim V hV z a (congrArg PrimeSpectrum.asIdeal hp)
    (projected_point_closed_in_finite_fiber f y.1 closed a.1 same) (reg a.1 same)

end FanoThreefolds.PanelE.GenusBound.Point
