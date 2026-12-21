import FanoThreefolds.NativeGenusBoundResidualSystem
import FanoThreefolds.LowGenusPrimitiveEquations
import FanoThreefolds.PanelEPointResiduals

open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.NonvanishingOpen (nonvanishingOpen)
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf)

universe u v
namespace FanoThreefolds.PanelE.GenusBound.Point
open LowGenus

attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] PanelG.RegularCut.cutTwistInvertible
@[instance_reducible] noncomputable local instance systemTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Y : Scheme.{u}} [IsIntegral X]

private theorem nonvanishing_divided (f : X ⟶ Y)
    (H : Y.Modules) [Stacks.Ample.IsInvertibleModule Y H]
    (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M]
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D]
    (e : M ⊗ divisorSheaf D ≅ (Scheme.Modules.pullback f).obj H)
    (a : Γ(H, ⊤)) (r : Γ(M, ⊤))
    (eq : pullbackSectionTop f H a = (fixedResidualMultiply M D ≫ e.hom).app ⊤ r)
    (x : X) : f x ∈ nonvanishingOpen Y H a ↔
      x ∉ D.support ∧ x ∈ nonvanishingOpen X M r := by
  let G := (Scheme.Modules.pullback f).obj H
  letI : Stacks.Ample.IsInvertibleModule X G := isInvertible_pullbackObj f H
  let t := pullbackGlobalSections f H a
  have base : zeroScheme X G t = D * zeroScheme X M r := by
    have val : t = (fixedResidualMultiply M D ≫ e.hom).app ⊤ r :=
      (pullbackGlobalSections_eq_pullbackSectionTop f H a).trans eq
    rw [val]
    by_cases z : r = 0
    · rw [z,map_zero,zeroScheme_zero,zeroScheme_zero,← Scheme.IdealSheafData.zero_eq_bot,mul_zero]
    exact fixedResidual_zeroScheme_mul M G D e r z
  have face : x ∈ nonvanishingOpen X G t ↔ f x ∈ nonvanishingOpen Y H a := by
    change x ∈ nonvanishingOpen X ((Scheme.Modules.pullback f).obj H)
      (pullbackGlobalSections f H a) ↔ _
    rw [Stacks.AlgebraicGeometry.GeneratingSectionsRestrict.nonvanishingOpen_pullbackGlobalSections] <;> rfl
  rw [← face]
  change x ∈ Stacks.Ample.nonvanishingLocus G t ↔
    x ∉ D.support ∧ x ∈ Stacks.Ample.nonvanishingLocus M r
  rw [mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme,
    mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme,base]
  change (¬ (x ∈ D.support ∨ x ∈ (zeroScheme X M r).support)) ↔
    x ∉ D.support ∧ x ∉ (zeroScheme X M r).support
  exact not_or

/-- Multiplying the subsystem by the common Cartier factor gives an
injective linear system downstairs. Its values vanish precisely when
the residual section vanishes or the common divisor intervenes. -/
theorem lift_system {V : Type v} [AddCommGroup V] [Module k V]
    (s : Y ⟶ Spec (.of k)) (f : X ⟶ Y) [IsIso f.c]
    (H : Y.Modules) [Stacks.Ample.IsInvertibleModule Y H]
    (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M]
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D]
    (e : M ⊗ divisorSheaf D ≅ (Scheme.Modules.pullback f).obj H)
    (t : X ⟶ Spec (.of k)) (face : t = f ≫ s)
    (R : V →ₗ[k] globalSectionsOverField k t M) (inj : Function.Injective R) :
    ∃ L : V →ₗ[k] globalSectionsOverField k s H, Function.Injective L ∧
      ∀ (a : V) (x : X), f x ∈ nonvanishingOpen Y H (L a) ↔
        x ∉ D.support ∧ x ∈ nonvanishingOpen X M (R a) := by
  subst t
  let G := (Scheme.Modules.pullback f).obj H
  letI : Stacks.Ample.IsInvertibleModule X G := isInvertible_pullbackObj f H
  let μ := (globalSectionsOverFieldMap k (f ≫ s) (fixedResidualMultiply M D ≫ e.hom)).hom
  have hμ : Function.Injective μ := (divide_cartier M G D e).1
  have bij : Function.Bijective (recognitionRestriction s H f) :=
    Scheme.Modules.bijective_pullbackGlobalSection_of_isIso_c f H
  let A := LinearEquiv.ofBijective (recognitionRestriction s H f) bij
  let L := A.symm.toLinearMap.comp (μ.comp R)
  refine ⟨L,A.symm.injective.comp (hμ.comp inj),fun a x => ?_⟩
  exact nonvanishing_divided f H M D e (L a) (R a) (A.apply_symm_apply (μ (R a))) x

set_option maxHeartbeats 600000 in
/-- No sum of two products can vanish on an independent subsystem
obtained by removing a common Cartier factor over a modification of
the supplied primitive anticanonical threefold. -/
theorem residual_no_two_products [IsAlgClosed k] [CharZero k]
    (s : Y ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim Y = 3) {d : ℤ} (v : AtVolume s dim d)
    (f : X ⟶ Y) [IsIso f.c] [Surjective f]
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D]
    {n : ℕ} (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k n))
    (tri : j ≫ projToSpecCoeff k n = f ≫ s)
    (e : PanelG.RegularCut.cutTwist j 1 ⊗ divisorSheaf D ≅
      (Scheme.Modules.pullback f).obj (sheafDual (canonicalBundle s)))
    (full : Function.Injective (pullbackSectionTop j (twistingSheaf (polyGrading k n) 1)))
    (Q : polyGrading k n 2) (nz : Q.val ≠ 0) (inc : PanelG.RegularCut.equationIdeal Q ≤ j.ker) :
    ¬ ∃ l : Fin 4 → polyGrading k n 1,
      Q.val = (l 0).val * (l 1).val + (l 2).val * (l 3).val := by
  classical
  let H := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule Y H := PanelG.threefoldAnticanonicalInvertible s dim
  let M := PanelG.RegularCut.cutTwist j 1
  letI : Stacks.Ample.IsInvertibleModule X M := PanelG.RegularCut.cutTwistInvertible j 1
  obtain ⟨L,inj,values⟩ := lift_system s f H M D e _ tri (restrictForms j 1)
    (restrictLinear_injective j full)
  let P (x : X) := (j x).asHomogeneousIdeal.toIdeal
  refine QuadricFactorial.noTwoProducts_of_prime_avoidance P (fun x => (j x).isPrime)
    (genericPoint X) (linear_zero_of_mem_genericPrime j full) ?_ Q nz
    (mem_imagePrime_of_equation j 2 Q inc)
  intro a c b nonzero outside outside'
  let T : Finset (globalSectionsOverField k s H) := {L c,L b}
  have transfer {z : polyGrading k n 1} (off : z ∉ Submodule.span k {a}) :
      L z ∉ Submodule.span k {L a} := by
    intro mem
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp mem
    exact off (Submodule.mem_span_singleton.mpr ⟨r,inj ((map_smul L r a).trans hr)⟩)
  have avoids (z) (hz : z ∈ T) : z ∉ Submodule.span k {L a} := by
    change z ∈ insert (L c) {L b} at hz
    rcases Finset.mem_insert.mp hz with first | second
    · rw [first]
      exact transfer outside
    · rw [Finset.mem_singleton.mp second]
      exact transfer outside'
  obtain ⟨amp,rho,index,_⟩ := v
  obtain ⟨y,_,on,off⟩ := primitiveMember_closedPoint_avoid_sections s dim H (Iso.refl H) amp
    (indexOneAnticanonicalGenerator s dim amp rho index) (L a)
    (fun z => nonzero (inj (z.trans (map_zero L).symm))) T avoids
  obtain ⟨x,rfl⟩ := f.surjective y
  have hc := (values c x).mp (off (L c) (by simp [T]))
  have hb := (values b x).mp (off (L b) (by simp [T]))
  refine ⟨x,?_,(nonvanishing_restrictForms_iff j 1 c x).1 hc.2,
    (nonvanishing_restrictForms_iff j 1 b x).1 hb.2⟩
  by_contra out
  have ha := (values a x).mpr ⟨hc.1,(nonvanishing_restrictForms_iff j 1 a x).2 out⟩
  exact (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme H (L a) (f x)).mp ha on

end FanoThreefolds.PanelE.GenusBound.Point
