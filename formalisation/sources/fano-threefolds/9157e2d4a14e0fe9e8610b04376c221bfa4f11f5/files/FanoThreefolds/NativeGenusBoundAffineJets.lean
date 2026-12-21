import FanoThreefolds.LowGenusSmoothAffinePoint
import FanoThreefolds.LowGenusCenteredPresentation

open MvPolynomial IsLocalRing
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open FanoThreefolds.PanelB.LinearSection (variableBasis variableBasis_apply)

universe u v
namespace FanoThreefolds.PanelE.GenusBound.Projection
open FanoThreefolds.PanelE.QuadricNet (firstJet_remainder)

/-- A rational smooth point of an integral affine variety, with the dimension
of its first jet algebra measured over the original field. -/
theorem exists_smooth_point (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (A : Type v) [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] :
    ∃ d : ℕ, ringKrullDim A = (d : WithBot ℕ∞) ∧
    ∃ (m : Ideal A) (hm : m.IsMaximal), letI := hm;
      Nonempty ((A ⧸ m) ≃ₐ[k] k) ∧
        Module.finrank k (Localization.AtPrime m ⧸ maximalIdeal (Localization.AtPrime m)^2) = d + 1 := by
  classical
  letI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  letI : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  letI : Algebra.FinitePresentation k A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  letI : Algebra.IsSmoothAt k (⊥ : Ideal A) :=
    (Algebra.isSmoothAt_bot_iff_isSeparableExtension k A k (FractionRing A)).mpr
      (Algebra.isSeparableExtension_of_perfectField k (FractionRing A))
  obtain ⟨f, hf, smooth⟩ := Algebra.IsSmoothAt.exists_notMem_smooth k (⊥ : Ideal A)
  have jac : (⊥ : Ideal A).jacobson = ⊥ :=
    (inferInstance : IsJacobsonRing A).out (Ideal.isRadical_bot : (⊥ : Ideal A).IsRadical)
  obtain ⟨m, ⟨_, hm⟩, hfm⟩ := (Ideal.eq_jacobson_iff_notMem.mp jac) f hf
  letI : m.IsMaximal := hm
  let R := Localization.AtPrime m
  have smoothOpen : ∃ g ∉ m, Algebra.Smooth k (Localization.Away g) := ⟨f, hfm, smooth⟩
  have regularity : (∃ g ∉ m, Algebra.Smooth k (Localization.Away g)) ↔ IsRegularLocalRing R :=
    (Algebra.isSmoothAt_tfae_of_isAlgClosed (k := k) m R).out 4 1
  letI : IsRegularLocalRing R := regularity.mp smoothOpen
  let e : k ≃ₐ[k] A ⧸ m := AlgEquiv.ofBijective (Algebra.ofId k (A ⧸ m))
    ⟨(algebraMap k (A ⧸ m)).injective, residue_algebraMap_surjective k A m⟩
  have dimR : ringKrullDim R = ringKrullDim A := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height m R,
      ← (Algebra.FiniteType.ringKrullDim_eq_height_of_isMaximal_and_length_eq_ringKrullDim k A).1 m]
  let ek : k ≃ₐ[k] ResidueField R := e.trans
    ((IsLocalization.AtPrime.equivQuotMaximalIdeal m R).restrictScalars k)
  have res : Module.finrank k (ResidueField R) = 1 := by
    rw [← ek.toLinearEquiv.finrank_eq, Module.finrank_self]
  letI : Module.Finite k (ResidueField R) := Module.Finite.equiv ek.toLinearEquiv
  let d := Module.finrank (ResidueField R) (CotangentSpace R)
  have eq : ringKrullDim A = (d : WithBot ℕ∞) :=
    (((IsRegularLocalRing.iff_finrank_cotangentSpace R).mp inferInstance).trans dimR).symm
  have cot : Module.finrank k (CotangentSpace R) = d := by
    have mul := Module.finrank_mul_finrank k (ResidueField R) (CotangentSpace R)
    rw [res,one_mul] at mul
    exact mul.symm
  refine ⟨d,eq,m,hm,⟨e.symm⟩,?_⟩
  change Module.finrank k (R ⧸ maximalIdeal R ^ 2) = d + 1
  rw [Stacks.LocalRing.MaximalIdealSq.finrank_quotient_maximalIdeal_sq k R, cot, res]

private theorem square_linear_part {k ι : Type*} [Field k] {a : MvPolynomial ι k}
    (h : a ∈ idealOfVars ι k ^ 2) : homogeneousComponent 1 a = 0 := by
  classical
  ext d
  rw [coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  split_ifs with eq
  · exact (mem_pow_idealOfVars_iff' 2 a).mp h d (by omega)
  · rfl

/-- The codimension of the first jets of all affine equations in the coordinate space
is computed on the actual two-jet quotient of their ideal at the origin. -/
theorem rank_linear_parts_of_jets {k : Type u} [Field k] {n d : ℕ}
    (p : Ideal (MvPolynomial (Fin (n + 1)) k)) (atZero : ∀ a ∈ p, a.coeff 0 = 0)
    (jets : Module.finrank k (MvPolynomial (Fin (n + 1)) k ⧸ (p ⊔ idealOfVars (Fin (n + 1)) k ^ 2)) = d + 1) :
    Module.finrank k ((p.restrictScalars k).map (homogeneousComponent 1)) + d = n + 1 := by
  classical
  let S := MvPolynomial (Fin (n + 1)) k
  let V := homogeneousSubmodule (Fin (n + 1)) k 1
  let J : Ideal S := p ⊔ idealOfVars (Fin (n + 1)) k ^ 2
  have fromP : p ≤ J := le_sup_left
  have fromSquare : idealOfVars (Fin (n + 1)) k ^ 2 ≤ J := le_sup_right
  let T := S ⧸ J
  let W := (p.restrictScalars k).map (homogeneousComponent 1)
  letI : Module.Finite k V := Module.Finite.of_basis (PanelB.LinearSection.variableBasis k n)
  have dimV : Module.finrank k V = n + 1 := by
    simpa using Module.finrank_eq_card_basis (PanelB.LinearSection.variableBasis k n)
  have lc (v : V) : v.val.coeff 0 = 0 := v.property.coeff_eq_zero (by simp)
  have properties {a : S} (ha : a ∈ J) : a.coeff 0 = 0 ∧ homogeneousComponent 1 a ∈ W := by
    obtain ⟨b,hb,c,hc,rfl⟩ := Submodule.mem_sup.mp ha
    have cc : c.coeff 0 = 0 := (mem_pow_idealOfVars_iff' 2 c).mp hc 0 (by simp)
    refine ⟨?_,?_⟩
    · change b.coeff 0 + c.coeff 0 = 0
      rw [atZero b hb,cc,add_zero]
    rw [map_add,square_linear_part hc,add_zero]
    exact ⟨b,hb,rfl⟩
  let val : k × V →ₗ[k] S := (Algebra.linearMap k S).comp (LinearMap.fst k k V) +
    V.subtype.comp (LinearMap.snd k k V)
  let f : k × V →ₗ[k] T := (Ideal.Quotient.mkₐ k J).toLinearMap.comp val
  have formula (z : k × V) : f z = Ideal.Quotient.mk J (C z.1 + z.2.val) := rfl
  have onto : Function.Surjective f := by
    intro y
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨(a.coeff 0,⟨homogeneousComponent 1 a,homogeneousComponent_mem 1 a⟩),?_⟩
    rw [formula]
    exact Ideal.Quotient.eq.mpr (fromSquare (firstJet_remainder a))
  have inJ (z : LinearMap.ker f) : C z.val.1 + z.val.2.val ∈ J :=
    Ideal.Quotient.eq_zero_iff_mem.mp ((formula z.val).symm.trans z.property)
  have firstZero (z : LinearMap.ker f) : z.val.1 = 0 := by
    have h := (properties (inJ z)).1
    change (C z.val.1 : S).coeff 0 + z.val.2.val.coeff 0 = 0 at h
    simpa only [coeff_zero_C,lc,add_zero] using h
  let e := V.subtype.comp ((LinearMap.snd k k V).comp (LinearMap.ker f).subtype)
  have inj : Function.Injective e := by
    intro a b h
    apply Subtype.ext
    exact Prod.ext ((firstZero a).trans (firstZero b).symm) (Subtype.ext h)
  have range : LinearMap.range e = W := by
    apply le_antisymm
    · rintro _ ⟨a,rfl⟩
      have mem := (properties (inJ a)).2
      rw [firstZero a,map_zero,zero_add,homogeneousComponent_eq_self a.val.2.property] at mem
      exact mem
    · rintro _ ⟨a,ha,rfl⟩
      have remainder := firstJet_remainder a
      rw [atZero a ha,map_zero,zero_add] at remainder
      have rel : homogeneousComponent 1 a ∈ J := by
        have sum := J.add_mem (fromSquare remainder) (fromP ha)
        simpa only [sub_add_cancel] using sum
      let z : k × V := (0,⟨homogeneousComponent 1 a,homogeneousComponent_mem 1 a⟩)
      have zero : f z = 0 := by
        rw [formula]
        change Ideal.Quotient.mk J (C 0 + homogeneousComponent 1 a) = 0
        rw [map_zero,zero_add]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr rel
      exact ⟨⟨z,zero⟩,rfl⟩
  have rank := f.finrank_range_add_finrank_ker
  have dk := (LinearEquiv.ofInjective e inj).finrank_eq
  rw [range] at dk
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,Module.finrank_prod,dimV,
    CommSemiring.finrank_self] at rank
  change Module.finrank k T = d + 1 at jets
  change Module.finrank k W + d = n + 1
  omega

/-- Transport the genuine stalk-jet dimension across a polynomial presentation
of an affine chart, with the marked rational point at the polynomial origin. -/
theorem chart_linear_part_rank {n d : ℕ} {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
    (φ : MvPolynomial (Fin (n + 1)) k →ₐ[k] A) (surj : Function.Surjective φ)
    (m : Ideal A) [m.IsMaximal] (center : (idealOfVars (Fin (n + 1)) k).map φ = m)
    (atZero : ∀ a ∈ RingHom.ker φ, a.coeff 0 = 0)
    (R : Type*) [CommRing R] [Algebra A R] [IsLocalization.AtPrime R m] [IsLocalRing R]
    [Algebra k R] [IsScalarTower k A R] (jets : Module.finrank k (R ⧸ maximalIdeal R ^ 2) = d + 1) :
    Module.finrank k (((RingHom.ker φ).restrictScalars k).map (homogeneousComponent 1)) + d = n + 1 := by
  let ψ := (Ideal.Quotient.mkₐ k (m ^ 2)).comp φ
  have onto : Function.Surjective ψ := (Ideal.Quotient.mkₐ_surjective k _).comp surj
  have ker : RingHom.ker ψ = RingHom.ker φ ⊔ idealOfVars (Fin (n + 1)) k ^ 2 := by
    calc RingHom.ker ψ = (m ^ 2).comap φ := by
           ext a
           exact Ideal.Quotient.eq_zero_iff_mem
      _ = RingHom.ker φ ⊔ idealOfVars (Fin (n + 1)) k ^ 2 := by
           rw [← center, ← Ideal.map_pow, Ideal.comap_map_of_surjective' φ surj, sup_comm]
  let first := (Ideal.quotientEquivAlgOfEq k ker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := ψ) onto)
  let second := (IsLocalization.AtPrime.equivQuotMaximalIdealPow m R 2).restrictScalars k
  exact rank_linear_parts_of_jets (d := d) _ atZero
    ((first.trans second).toLinearEquiv.finrank_eq.trans jets)

theorem polynomial_dimension (k : Type u) [Field k] (n : ℕ) :
    ringKrullDim (MvPolynomial (Fin n) k) = (n : WithBot ℕ∞) := by
  rw [Stacks.MvPolynomial.ringKrullDim_mvPolynomial k (Fin n),Nat.card_fin]

/-- The dimension formula in a finite presentation by affine coordinates. -/
theorem chart_height_add_dimension {n d : ℕ} {k : Type u} [Field k] {A : Type v} [CommRing A]
    [IsDomain A] [Algebra k A] (φ : MvPolynomial (Fin n) k →ₐ[k] A) (surj : Function.Surjective φ)
    (dim : ringKrullDim A = (d : WithBot ℕ∞)) : (RingHom.ker φ).height + (d : ℕ∞) = n := by
  let S := MvPolynomial (Fin n) k
  let p : Ideal S := RingHom.ker φ
  letI : p.IsPrime := RingHom.ker_isPrime φ
  let e := Ideal.quotientKerAlgEquivOfSurjective (f := φ) surj
  have dimQ : ringKrullDim (S ⧸ p) = (d : WithBot ℕ∞) :=
    (ringKrullDim_eq_of_ringEquiv e.toRingEquiv).trans dim
  have dimS : ringKrullDim S = (n : WithBot ℕ∞) := polynomial_dimension k n
  have eq := Stacks.Spectrum.LocalDimensionFormula.ringKrullDim_eq_height_add_ringKrullDim_quotient k S p
  rw [dimS,dimQ] at eq
  exact WithBot.coe_injective eq.symm

/-- At the origin in coordinates centred at a rational point, the original
maximal ideal is generated by the variables and all relations have zero
constant coefficient. -/
theorem centered_presentation_point {k : Type u} [Field k] {n : ℕ} {A : Type v} [CommRing A] [Algebra k A]
    (x : Fin (n + 1) → A) (generates : Algebra.adjoin k (Set.range x) = ⊤)
    (ε : A →ₐ[k] k) (zero : ∀ i, ε (x i) = 0) :
    Function.Surjective (aeval x : MvPolynomial (Fin (n + 1)) k →ₐ[k] A) ∧
      (idealOfVars (Fin (n + 1)) k).map (aeval x : MvPolynomial (Fin (n + 1)) k →ₐ[k] A) = RingHom.ker ε ∧
      ∀ a ∈ RingHom.ker (aeval x : MvPolynomial (Fin (n + 1)) k →ₐ[k] A), a.coeff 0 = 0 := by
  let φ : MvPolynomial (Fin (n + 1)) k →ₐ[k] A := aeval x
  let aug : MvPolynomial (Fin (n + 1)) k →ₐ[k] k := aeval (0 : Fin (n + 1) → k)
  have surj : Function.Surjective φ := (AlgHom.range_eq_top φ).mp
    ((MvPolynomial.aeval_range _).trans generates)
  have comp : ε.comp φ = aug := by
    apply MvPolynomial.algHom_ext
    intro a
    simpa only [φ,aug,AlgHom.comp_apply,aeval_X,Pi.zero_apply] using zero a
  have comap : (RingHom.ker ε).comap φ = idealOfVars (Fin (n + 1)) k := by
    change RingHom.ker (ε.comp φ) = _
    rw [comp]
    exact MvPolynomial.ker_aeval_zero k (n + 1)
  refine ⟨surj,?_,?_⟩
  · rw [← comap]
    exact Ideal.map_comap_of_surjective φ surj (RingHom.ker ε)
  · intro a ha
    have ev : aug a = 0 := by
      rw [← comp,AlgHom.comp_apply,show φ a = 0 from ha,map_zero]
    simpa only [aug,aeval_zero,Algebra.algebraMap_self_apply,constantCoeff_eq] using ev

/-- Independent centred coordinates have no affine-linear polynomial relation. -/
theorem centered_presentation_no_linear {k : Type u} [Field k] {n : ℕ} {A : Type v} [CommRing A] [Algebra k A]
    (x : Fin (n + 1) → A) (ind : LinearIndependent k x)
    (atZero : ∀ a ∈ RingHom.ker (aeval x : MvPolynomial (Fin (n + 1)) k →ₐ[k] A), a.coeff 0 = 0)
    (a : MvPolynomial (Fin (n + 1)) k) (van : a ∈ RingHom.ker (aeval x : MvPolynomial (Fin (n + 1)) k →ₐ[k] A))
    (deg : a.totalDegree ≤ 1) : a = 0 := by
  have homogeneous : a.IsHomogeneous 1 := by
    intro b hb
    change Finsupp.weight (fun _ : Fin (n + 1) => (1 : ℕ)) b = 1
    rw [← Finsupp.degree_eq_weight_one]
    have bound : b.degree ≤ 1 := (le_totalDegree (mem_support_iff.mpr hb)).trans deg
    have nonzero : b.degree ≠ 0 := by
      intro h
      have hb0 := (Finsupp.degree_eq_zero_iff b).mp h
      rw [hb0] at hb
      exact hb (atZero a van)
    omega
  let L := (aeval x : MvPolynomial (Fin (n + 1)) k →ₐ[k] A).toLinearMap.comp (polyGrading k n 1).subtype
  have onBasis : L ∘ (variableBasis k n) = x := by
    funext i
    rw [Function.comp_apply,variableBasis_apply]
    exact aeval_X x i
  have inj : Function.Injective L := LinearMap.injective_of_linearIndependent (variableBasis k n).span_eq
    (by rw [onBasis]; exact ind)
  have eq : (⟨a,homogeneous⟩ : polyGrading k n 1) = 0 := inj
    ((show L ⟨a,homogeneous⟩ = 0 from van).trans (map_zero L).symm)
  exact congrArg Subtype.val eq

end FanoThreefolds.PanelE.GenusBound.Projection
