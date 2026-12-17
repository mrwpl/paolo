import FanoThreefolds.PanelEConicSubsystem
import FanoThreefolds.PanelESectionJets
import Mathlib.LinearAlgebra.Dimension.Constructions
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.FibreRegularity
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularStalk
import StacksFrontier.RingTheory.LocalRing.CotangentQuotient

section

universe u v

namespace FanoThreefolds.PanelE

/-- At a rational point, equations of order at least two act in the second jet
algebra through their residue-field span. This bounds the colength of their
ideal from below in terms of the actual quotient by the cube. -/
theorem secondJet_finrank_le_colength_add_card {k : Type u} [Field k]
    {R : Type v} [CommRing R] [Algebra k R] (m : Ideal R)
    (rational : ∀ a : R, ∃ c : k, a - algebraMap k R c ∈ m)
    [Module.Finite k (R ⧸ m ^ 3)] {ι : Type*} [Fintype ι]
    (f : ι → R) (second : ∀ i, f i ∈ m ^ 2)
    [Module.Finite k (R ⧸ Ideal.span (Set.range f))] :
    Module.finrank k (R ⧸ m ^ 3) ≤
      Module.finrank k (R ⧸ Ideal.span (Set.range f)) + Fintype.card ι := by
  let I := Ideal.span (Set.range f)
  let T := R ⧸ m ^ 3
  let π : R →ₐ[k] T := Ideal.Quotient.mkₐ k (m ^ 3)
  let W := Submodule.span k (Set.range fun i => π (f i))
  have inside : I ≤ m ^ 2 := Ideal.span_le.mpr (Set.range_subset_iff.mpr second)
  have images (x : R) (hx : x ∈ I) : π x ∈ W := by
    change x ∈ Submodule.span R (Set.range f) at hx
    induction hx using Submodule.span_induction with
    | mem _ hi =>
      obtain ⟨i,rfl⟩ := hi
      exact Submodule.subset_span ⟨i,rfl⟩
    | zero => simpa only [map_zero] using W.zero_mem
    | add a b _ _ ha hb => simpa only [map_add] using W.add_mem ha hb
    | smul a x hx ih =>
      obtain ⟨c,hc⟩ := rational a
      have zero : π ((a - algebraMap k R c) * x) = 0 := by
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        rw [show m ^ 3 = m * m ^ 2 from pow_succ' m 2]
        exact Ideal.mul_mem_mul hc (inside hx)
      rw [sub_mul,map_sub,sub_eq_zero] at zero
      have coeff : π (a*x) = c • π x := zero.trans (by rw [map_mul,π.commutes,Algebra.smul_def])
      change π (a*x) ∈ W
      rw [coeff]
      exact W.smul_mem c ih
  let p := W.mkQ.comp π.toLinearMap
  have kill : I.restrictScalars k ≤ LinearMap.ker p := by
    intro x hx
    exact (Submodule.Quotient.mk_eq_zero W).mpr (images x hx)
  let φ := (I.restrictScalars k).liftQ p kill
  have onto : Function.Surjective φ := by
    intro y
    obtain ⟨z,rfl⟩ := W.mkQ_surjective y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mkₐ_surjective k (m ^ 3) z
    exact ⟨Submodule.Quotient.mk x,rfl⟩
  let e := Submodule.Quotient.restrictScalarsEquiv k I
  letI : Module.Finite k (R ⧸ I.restrictScalars k) := Module.Finite.equiv e.symm
  have bound := LinearMap.finrank_le_finrank_of_surjective onto
  change Module.finrank k (T ⧸ W) ≤ Module.finrank k (R ⧸ I.restrictScalars k) at bound
  rw [e.finrank_eq] at bound
  have generators : Module.finrank k W ≤ Fintype.card ι :=
    finrank_range_le_card (R := k) (fun i => π (f i))
  exact W.finrank_quotient_add_finrank.symm.le.trans (Nat.add_le_add bound generators)

/-- Three equations cutting length at most six cannot all have zero first
jets once the length of the second jet algebra is at least ten. -/
theorem exists_nonzero_firstJet_of_tripleColength_le_six {k : Type u} [Field k]
    {R : Type v} [CommRing R] [Algebra k R] (m : Ideal R)
    (rational : ∀ a : R, ∃ c : k, a - algebraMap k R c ∈ m)
    (ten : 10 ≤ Module.finrank k (R ⧸ m ^ 3))
    (f : Fin 3 → R) [Module.Finite k (R ⧸ Ideal.span (Set.range f))]
    (six : Module.finrank k (R ⧸ Ideal.span (Set.range f)) ≤ 6) :
    ∃ j, f j ∉ m ^ 2 := by
  classical
  by_contra! second
  letI : Module.Finite k (R ⧸ m ^ 3) := Module.finite_of_finrank_pos (by omega)
  have bound := secondJet_finrank_le_colength_add_card m rational f second
  rw [Fintype.card_fin] at bound
  omega

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite

universe u
namespace FanoThreefolds.PanelE

@[instance_reducible] noncomputable local instance reducedConicTestMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

/-- A product in the square of a test ideal forces its first factor to vanish on
the reduced closure of all points where the other factor escapes that square. -/
theorem quotient_le_reduced_test {X : Scheme.{u}} (Q D I : X.IdealSheafData) (T : Set X)
    (transverse : ∀ x ∈ T, ¬ AlgebraicGeometry.IdealSheafData.stalk D x ≤
      AlgebraicGeometry.IdealSheafData.stalk I x ^ 2) (product : Q * D ≤ I ^ 2) :
    Q ≤ Scheme.IdealSheafData.vanishingIdeal (TopologicalSpace.Closeds.closure T) := by
  apply Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mp
  apply TopologicalSpace.Closeds.closure_le.mpr
  intro x hx
  by_contra outside
  have unit := (AlgebraicGeometry.IdealSheafData.stalk_eq_top_iff_not_mem_support Q x).2 outside
  have hs := AlgebraicGeometry.IdealSheafData.stalk_mono product x
  rw [AlgebraicGeometry.IdealSheafData.stalk_mul, AlgebraicGeometry.IdealSheafData.stalk_pow,
    unit, Ideal.top_mul] at hs
  exact transverse x hx hs

private theorem reducedTestZero {X Y : Scheme.{u}} (m : Y ⟶ X) (L : X.Modules)
    [Stacks.Ample.IsInvertibleModule X L] (v : Γ(L,⊤)) :
    pullbackGlobalSections m L v = 0 ↔ zeroScheme X L v ≤ m.ker :=
  (pullbackSection_eq_zero_iff_factorsThrough_zeroScheme X L v m).trans
    (factorsThrough_ideal_iff_ideal_le_ker _ m)

/-- Divide a conic relation on the actual first Cartier member by its original
equation. The quotient vanishes scheme-theoretically on the reduced closure of
the test points. The common testing ideal need not be Cartier on the member. -/
theorem conicRelation_quotient_on_reduced_test {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (H : X.Modules) [iH : Stacks.Ample.IsInvertibleModule X H]
    (t : H.sections) (reg : IsRegularSection X.presheaf X.ringCatSheaf.property t)
    (a b c : Γ(H,⊤)) (I : X.IdealSheafData) (T : Set X)
    (ha : zeroScheme X H a ≤ I) (hb : zeroScheme X H b ≤ I) (hc : zeroScheme X H c ≤ I) :
    let D := zeroScheme X H (t.eval (op ⊤))
    let G := (Scheme.Modules.pullback D.subschemeι).obj H
    (∀ x ∈ T, ¬ AlgebraicGeometry.IdealSheafData.stalk D x ≤
      AlgebraicGeometry.IdealSheafData.stalk I x ^ 2) →
    PanelB.polarizationProduct G (pullbackSectionTop D.subschemeι H a) (pullbackSectionTop D.subschemeι H c) =
      PanelB.polarizationProduct G (pullbackSectionTop D.subschemeι H b) (pullbackSectionTop D.subschemeι H b) →
    ∃ d : Γ(H,⊤), PanelB.polarizationProduct H a c - PanelB.polarizationProduct H b b =
        PanelB.polarizationProduct H d (t.eval (op ⊤)) ∧
      pullbackGlobalSections
        (Scheme.IdealSheafData.vanishingIdeal (TopologicalSpace.Closeds.closure T)).subschemeι H d = 0 := by
  intro D G transverse conic
  -- The empty Cartier divisor recovers unrestricted factorization on the first member.
  let E : D.subscheme.IdealSheafData := ⊤
  let m := E.subschemeι ≫ D.subschemeι
  have empty (v : Γ(H,⊤)) : pullbackGlobalSections m H v = 0 := by
    apply (reducedTestZero m H v).mpr
    rw [Scheme.ker_eq_top_of_isEmpty m]
    exact le_top
  obtain ⟨d,divides,_⟩ := conicRelation_exists_quotient_vanishing s H t reg a b c E
    Stacks.Divisors.isEffectiveCartierDivisor_top (empty a) (empty b) (empty c) conic
  refine ⟨d,divides,(reducedTestZero _ H d).mpr ?_⟩
  rw [Scheme.IdealSheafData.ker_subschemeι]
  apply quotient_le_reduced_test _ D I T transverse
  let L := H ⊗ H
  letI := Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ H iH
  letI : Stacks.Ample.IsInvertibleModule X L := Stacks.InvertibleBridge.isInvertible_iff.mpr
    (Stacks.SheafOfModules.isInvertible_tensorSheaf X.presheaf X.ringCatSheaf.2 H H)
  let J := I ^ 2
  let R := recognitionRestriction s L J.subschemeι
  have zero (z : Γ(L,⊤)) : R z = 0 ↔ zeroScheme X L z ≤ J := by
    change pullbackSectionTop J.subschemeι L z = 0 ↔ _
    rw [← pullbackGlobalSections_eq_pullbackSectionTop, reducedTestZero, J.ker_subschemeι]
  have mult (x y : Γ(H,⊤)) (hx : zeroScheme X H x ≤ I) (hy : zeroScheme X H y ≤ I) :
      R (PanelB.polarizationProduct H x y) = 0 := by
    apply (zero _).mpr
    rw [zeroSchemeTensor_productIdeals H H x y]
    exact (mul_le_mul' hx hy).trans_eq (pow_two I).symm
  have diff := (zero _).mp ((map_sub R _ _).trans
    (sub_eq_zero.mpr ((mult a c ha hc).trans (mult b b hb hb).symm)))
  rw [divides, zeroSchemeTensor_productIdeals H H d (t.eval (op ⊤))] at diff
  exact diff

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite IsLocalRing
open TopologicalSpace

universe u v
namespace FanoThreefolds.PanelE

@[instance_reducible] noncomputable local instance smoothConicSampleTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

/-- A surjection of regular local rings killing a nonzerodivisor kills an
element with nonzero cotangent class. -/
theorem regularQuotient_kernel_not_le_maximalSquare
    {R : Type u} {B : Type v} [CommRing R] [CommRing B] [IsRegularLocalRing R] [IsRegularLocalRing B]
    (q : R →+* B) (onto : Function.Surjective q) {t : R} (reg : IsRegular t) (kill : q t = 0) :
    ¬ RingHom.ker q ≤ maximalIdeal R ^ 2 := by
  intro small
  letI : Algebra R B := q.toAlgebra
  letI : IsLocalHom (algebraMap R B) := IsLocalHom.of_surjective _ onto
  have eqr := finrank_cotangentSpace_eq_of_ker_le_sq (A := R) (B := B) onto small
  let n := Module.finrank (ResidueField R) (CotangentSpace R)
  have rd : ringKrullDim R = (n : WithBot ℕ∞) :=
    ((IsRegularLocalRing.iff_finrank_cotangentSpace R).mp inferInstance).symm
  have bd : ringKrullDim B = (n : WithBot ℕ∞) :=
    ((IsRegularLocalRing.iff_finrank_cotangentSpace B).mp inferInstance).symm.trans
      (congrArg (fun r : ℕ => (r : WithBot ℕ∞)) eqr.symm)
  have drop := ringKrullDim_succ_le_of_surjective q onto reg.mem_nonZeroDivisors kill
  rw [rd,bd] at drop
  have bad : ((n+1 : ℕ) : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) := by
    push_cast
    exact drop
  exact (Nat.not_succ_le_self n) ((Nat.cast_le (α := WithBot ℕ∞)).mp bad)

/-- At a smooth point of a Cartier divisor on a smooth variety the actual
ambient ideal of the divisor escapes the square of every scheme ideal supported
there. Smoothness of the divisor is local at the specified point. -/
theorem smoothCartierPoint_transverse {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [Smooth s] (D : X.IdealSheafData)
    (cart : Stacks.Divisors.IsEffectiveCartierDivisor D) (y : D.subscheme)
    (smooth : InfinitesimalLifting.SmoothAt (D.subschemeι ≫ s) y)
    (I : X.IdealSheafData) (onCentre : D.subschemeι y ∈ I.support) :
    ¬ AlgebraicGeometry.IdealSheafData.stalk D (D.subschemeι y) ≤
      AlgebraicGeometry.IdealSheafData.stalk I (D.subschemeι y) ^ 2 := by
  let x := D.subschemeι y
  let R := X.presheaf.stalk x
  let B := D.subscheme.presheaf.stalk y
  let q : R →+* B := (D.subschemeι.stalkMap y).hom
  letI : IsRegularLocalRing R := isRegularLocalRing_stalk_of_smooth_over_field s x
  letI : Algebra k (D.subscheme.residueField y) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (D.subschemeι ≫ s).appTop ≫ D.subscheme.Γevaluation y).hom.toAlgebra
  letI : IsRegularLocalRing B :=
    (smoothAt_iff_isRegularLocalRing_stalk (D.subschemeι ≫ s) y
      (Algebra.isSeparableExtension_of_perfectField k _)).mp smooth
  have kernel : RingHom.ker q = AlgebraicGeometry.IdealSheafData.stalk D x :=
    (AlgebraicGeometry.IdealSheafData.stalk_ker_of_isClosedImmersion D.subschemeι y).symm.trans
      (congrArg (fun J : X.IdealSheafData => AlgebraicGeometry.IdealSheafData.stalk J x) D.ker_subschemeι)
  obtain ⟨t,reg,ht⟩ :=
    Stacks.Divisors.exists_isRegular_stalk_eq_span_of_isEffectiveCartierDivisor D cart x
  have kt : q t = 0 := RingHom.mem_ker.mp (show t ∈ RingHom.ker q by
    rw [kernel,ht]
    exact Ideal.mem_span_singleton_self t)
  have proper : AlgebraicGeometry.IdealSheafData.stalk I x ≠ ⊤ := fun top =>
    (AlgebraicGeometry.IdealSheafData.stalk_eq_top_iff_not_mem_support I x).mp top onCentre
  intro h
  apply regularQuotient_kernel_not_le_maximalSquare q (D.subschemeι.stalkMap_surjective y) reg kt
  rw [kernel]
  refine le_trans h ?_
  rw [pow_two,pow_two]
  exact mul_le_mul' (le_maximalIdeal proper) (le_maximalIdeal proper)

/-- The literal reduced union of finitely many closed original points. -/
noncomputable def finiteConicSample {X : Scheme.{u}} {n : ℕ} (x : Fin n → X)
    (closed : ∀ i, IsClosed ({x i} : Set X)) : X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨Set.range x,by
    rw [Set.range_eq_iUnion]
    exact isClosed_iUnion_of_finite closed⟩

/-- The quotient of an actual conic relation on a Cartier member vanishes
on any finite reduced sample of smooth points where all three sections vanish. -/
theorem conicRelation_quotient_on_finite_smooth_sample {k : Type u} [Field k] [PerfectField k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [Smooth s] (H : X.Modules)
    [Stacks.Ample.IsInvertibleModule X H] (t : H.sections)
    (reg : IsRegularSection X.presheaf X.ringCatSheaf.property t) (a b c : Γ(H,⊤)) {n : ℕ} :
    let D := zeroScheme X H (t.eval (op ⊤))
    let G := (Scheme.Modules.pullback D.subschemeι).obj H
    ∀ (y : Fin n → D.subscheme) (closed : ∀ i, IsClosed ({D.subschemeι (y i)} : Set X)),
    (∀ i, InfinitesimalLifting.SmoothAt (D.subschemeι ≫ s) (y i)) →
    let I := finiteConicSample (fun i => D.subschemeι (y i)) closed
    zeroScheme X H a ≤ I → zeroScheme X H b ≤ I → zeroScheme X H c ≤ I →
    PanelB.polarizationProduct G (pullbackSectionTop D.subschemeι H a) (pullbackSectionTop D.subschemeι H c) =
      PanelB.polarizationProduct G (pullbackSectionTop D.subschemeι H b) (pullbackSectionTop D.subschemeι H b) →
    ∃ d : Γ(H,⊤), PanelB.polarizationProduct H a c - PanelB.polarizationProduct H b b =
        PanelB.polarizationProduct H d (t.eval (op ⊤)) ∧ pullbackGlobalSections I.subschemeι H d = 0 := by
  intro D G y closed smooth I ha hb hc relation
  let x : Fin n → X := fun i => D.subschemeι (y i)
  have cl : IsClosed (Set.range x) := by
    rw [Set.range_eq_iUnion]
    exact isClosed_iUnion_of_finite closed
  let Z : Closeds X := ⟨Set.range x,cl⟩
  have closure : Closeds.closure (Set.range x) = Z := SetLike.coe_injective cl.closure_eq
  have cart : Stacks.Divisors.IsEffectiveCartierDivisor D :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X H t).mpr reg
  have transverse : ∀ p ∈ Set.range x, ¬ AlgebraicGeometry.IdealSheafData.stalk D p ≤
      AlgebraicGeometry.IdealSheafData.stalk I p ^ 2 := by
    rintro p ⟨i,rfl⟩
    apply smoothCartierPoint_transverse s D cart (y i) (smooth i) I
    change x i ∈ ((Scheme.IdealSheafData.vanishingIdeal Z).support : Set X)
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact Set.mem_range_self i
  obtain ⟨d,eqn,van⟩ := conicRelation_quotient_on_reduced_test s H t reg a b c I (Set.range x)
    ha hb hc transverse relation
  refine ⟨d,eqn,?_⟩
  rw [closure] at van
  exact van

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u
namespace FanoThreefolds.PanelE

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The local first-jet criterion on the original Cartier subscheme. It uses the
actual stalk ideal and includes nonclosed points. -/
theorem cartierMember_regularStalk_iff_firstJet {X : Scheme.{u}} (smoothX : IsRegular X)
    (D : X.IdealSheafData) (cart : Stacks.Divisors.IsEffectiveCartierDivisor D) (y : D.subscheme) :
    IsRegularLocalRing (D.subscheme.presheaf.stalk y) ↔
      ¬ AlgebraicGeometry.IdealSheafData.stalk D (D.subschemeι y) ≤
        maximalIdeal (X.presheaf.stalk (D.subschemeι y)) ^ 2 := by
  let x := D.subschemeι y
  let R := X.presheaf.stalk x
  let B := D.subscheme.presheaf.stalk y
  let q : R →+* B := (D.subschemeι.stalkMap y).hom
  letI : IsRegularLocalRing R := smoothX.isRegularLocalRing_stalk x
  have onto : Function.Surjective q := D.subschemeι.stalkMap_surjective y
  have kernel : RingHom.ker q = AlgebraicGeometry.IdealSheafData.stalk D x :=
    (AlgebraicGeometry.IdealSheafData.stalk_ker_of_isClosedImmersion D.subschemeι y).symm.trans
      (congrArg (fun J : X.IdealSheafData => AlgebraicGeometry.IdealSheafData.stalk J x) D.ker_subschemeι)
  obtain ⟨t,rt,gen⟩ := Stacks.Divisors.exists_isRegular_stalk_eq_span_of_isEffectiveCartierDivisor D cart x
  have kt : t ∈ RingHom.ker q := by rw [kernel,gen]; exact Ideal.mem_span_singleton_self t
  constructor
  · intro h
    letI : IsRegularLocalRing B := h
    rw [← kernel]
    exact regularQuotient_kernel_not_le_maximalSquare q onto rt (RingHom.mem_ker.mp kt)
  · intro h
    have ht : t ∉ maximalIdeal R ^ 2 := fun ht => h (gen.trans_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ht)))
    have tm : t ∈ maximalIdeal R := le_maximalIdeal (RingHom.ker_ne_top q) kt
    letI : IsRegularLocalRing (R ⧸ Ideal.span {t}) :=
      Stacks.RegularLocalRing.DirectedColimit.isRegularLocalRing_quotient_span_singleton tm ht
    exact IsRegularLocalRing.of_ringEquiv ((Ideal.quotEquivOfEq (kernel.trans gen).symm).trans
      (RingHom.quotientKerEquivOfSurjective onto))

/-- Regularity of a particular original member is exactly first-order vanishing
with a nonzero linear term at every point on that member. -/
theorem cartierMember_regular_iff_firstJets {X : Scheme.{u}} [IsLocallyNoetherian X]
    (ambient : IsRegular X) (D : X.IdealSheafData)
    (cart : Stacks.Divisors.IsEffectiveCartierDivisor D) :
    IsRegular D.subscheme ↔ ∀ y : D.subscheme,
      ¬ AlgebraicGeometry.IdealSheafData.stalk D (D.subschemeι y) ≤
        maximalIdeal (X.presheaf.stalk (D.subschemeι y)) ^ 2 := by
  constructor
  · intro h y
    exact (cartierMember_regularStalk_iff_firstJet ambient D cart y).mp (h.isRegularLocalRing_stalk y)
  · intro jets
    apply (isRegular_iff_regular_stalks D.subscheme).2
    refine ⟨LocallyOfFiniteType.isLocallyNoetherian D.subschemeι, fun y => ?_⟩
    exact (cartierMember_regularStalk_iff_firstJet ambient D cart y).2 (jets y)

end FanoThreefolds.PanelE

end

