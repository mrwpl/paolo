import FanoThreefolds.NativeGenusBoundGeometricFibre
import FanoThreefolds.NativeGenusBoundPencilPoint

/-! Projection from a curve by means of its normal derivatives.
The critical system already supplies the derivatives of all
sections vanishing along the curve. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory Module
open Stacks.ProjectiveFromSections (resT)

universe u v w z
namespace FanoThreefolds.PanelE.GenusBound.Ratio
open Point
noncomputable section

attribute [local instance] recognitionDivisorInvertible
@[instance_reducible] noncomputable local instance pencilLossTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X C : Scheme.{u}}
    {V : Type v} [AddCommGroup V] [Module k V]
    {W : Type w} [AddCommGroup W] [Module k W]
    {H : Type z} [AddCommGroup H] [Module k H] [FiniteDimensional k H]
    (s : X ⟶ Spec (.of k)) (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M]

/-- A normal derivative detects the first jet in every local
frame. This is the property supplied by the twisted ideal sequence. -/
def TestsJets (i : C ⟶ X) (T : W →ₗ[k] globalSectionsOverField k s (M ⊗ M))
    (E : C.Modules) (δ : curveKernel s i M T →ₗ[k] globalSectionsOverField k (i ≫ s) E) : Prop :=
  ∀ {S : Scheme.{u}} (p : S ⟶ C) [IsAffine S]
    {U : X.Opens} (_ : IsAffineOpen U) (inside : ⊤ ≤ (p ≫ i) ⁻¹ᵁ U),
    Function.Surjective ((p ≫ i).appLE U ⊤ inside).hom →
    ∀ (f : Γ(M ⊗ M,U) ≃ₗ[Γ(X,U)] Γ(X,U)) (w : curveKernel s i M T),
      pullbackGlobalSections p E (δ w) = 0 →
      f (resT (L:=M ⊗ M) U (T w)) ∈ RingHom.ker ((p ≫ i).appLE U ⊤ inside).hom ^ 2

theorem derivative_exists (D : X.IdealSheafData)
    (T : W →ₗ[k] globalSectionsOverField k s (M ⊗ M)) :
    let i := D.subschemeι
    let E := twistedConormal i (M ⊗ M)
    ∃ δ : curveKernel s i M T →ₗ[k] globalSectionsOverField k (i ≫ s) E,
      TestsJets s M i T E δ := by
  intro i E
  letI : Stacks.Ample.IsInvertibleModule X (M ⊗ M) :=
    inferInstanceAs (Stacks.Ample.IsInvertibleModule X (Scheme.Modules.tensorObj M M))
  let K := curveKernel s i M T
  have van (w : K) : pullbackGlobalSections i (M ⊗ M) (T w) = 0 := by
    have v : ((recognitionRestriction s (M ⊗ M) i).comp T) w.val = 0 :=
      LinearMap.mem_ker.mp w.property
    exact (restriction_value s (M ⊗ M) i (T w)).symm.trans v
  exact normal_lift s D (M ⊗ M) (T.comp K.subtype) van

variable [IsIntegral X] [FiniteDimensional k V] [FiniteDimensional k W]
    [IsAlgClosed k] [CharZero k]

set_option maxHeartbeats 600000 in
/-- For the critical subsystem the derivative is onto on global
sections. The same loss holds for any larger product system in
which every product through the centre still vanishes doubly. -/
theorem pencil_loss (i : C ⟶ X) [IsClosedImmersion i] [IsIntegral C]
    [IsLocallyNoetherian C] [proper : IsProper (i ≫ s)]
    (μ : V →ₗ[k] V →ₗ[k] W) (crit : Critical μ) (swap : ∀ x y, μ x y = μ y x)
    (R : V →ₗ[k] globalSectionsOverField k s M)
    (T : W →ₗ[k] globalSectionsOverField k s (M ⊗ M))
    (prod : ∀ x y, T (μ x y) = productMap s M (R x) (R y))
    (charts : ChartGeneration s M R)
    (e : ℕ) (pos : 1 ≤ e) (small : e ≤ 2)
    (onto : Function.Surjective (curveForms s i M R))
    (dim : finrank k V = finrank k (LinearMap.ker (curveForms s i M R)) + e + 1)
    (cut : finrank k W ≤ finrank k (curveKernel s i M T) + 2 * e + 1)
    (d : topologicalKrullDim C ≤ 1) (Q : C.Modules) [Stacks.Ample.IsInvertibleModule C Q]
    (deg : invertibleCurveDegree k (i ≫ s) d Q = 1)
    (x y : globalSectionsOverField k (i ≫ s) Q)
    (xn : x ≠ 0) (yn : y ∉ Submodule.span k {x})
    (E : C.Modules) [SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} E 2]
    [FiniteDimensional k (globalSectionsOverField k (i ≫ s) E)]
    (δ : curveKernel s i M T →ₗ[k] globalSectionsOverField k (i ≫ s) E)
    (jet : TestsJets s M i T E δ)
    (ν : W →ₗ[k] H) (G : Submodule k H)
    (link : ∀ w, ν w ∈ G → T w ∈ doubleSpace s i M) :
    Function.Surjective δ ∧ finrank k G + (2 * e + 1) +
      finrank k (globalSectionsOverField k (i ≫ s) E) ≤ finrank k H := by
  let t := i ≫ s
  letI : IsProper t := proper
  let L := (Scheme.Modules.pullback i).obj M
  letI : Stacks.Ample.IsInvertibleModule C L := isInvertible_pullbackObj i M
  letI : SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} L 1 :=
    AlgebraicGeometry.SheafOfModules.isFiniteLocallyFreeOfRank_one_of_isInvertible C L
  let A := degreeOnePencil t Q E
  let B := degreeOnePencil t Q L
  let r := curveForms s i M R
  let K := curveKernel s i M T
  let P := fun a => (LinearMap.range (B a)).comap r
  have inj (a : globalSectionsOverField k t Q) (na : a ≠ 0) : Function.Injective (A a) :=
    (pencil_point_rank t Q d deg E 2 (by decide) a na).1
  have fib (a : globalSectionsOverField k t Q) (na : a ≠ 0) :
      (∀ u v, u ∈ LinearMap.ker r → μ u v ∈ K) ∧
      finrank k W = finrank k K + 2 * e + 1 ∧
      (∀ z, ∃ w : K, z - δ w ∈ LinearMap.range (A a)) ∧
      (∀ w : K, δ w ∈ LinearMap.range (A a) ↔ w.val ∈ mixedSpace μ (LinearMap.ker r) (P a)) ∧
      ∀ w, T w ∈ doubleSpace s i M → w ∈ K ∧ w ∈ mixedSpace μ (LinearMap.ker r) (P a) := by
    let p := (zeroScheme C Q a).subschemeι
    letI : IsIso (p ≫ t) := pencil_point t Q d deg a na
    letI : IsIso ((p ≫ i) ≫ s) := by
      rw [Category.assoc]
      exact inferInstanceAs (IsIso (p ≫ t))
    letI : IsAffine (zeroScheme C Q a).subscheme := isAffine_of_isAffineHom (p ≫ t)
    obtain ⟨_,rank,kerA⟩ := pencil_point_rank t Q d deg E 2 (by decide) a na
    obtain ⟨_,_,kerB⟩ := pencil_point_rank t Q d deg L 1 (by decide) a na
    refine geometric_fibre s i M μ crit swap R T prod charts e pos small dim cut p
      (P a) (fun u => kerB (r u)) δ (LinearMap.range (A a)) rank ?_
    intro U aff inside sur f w hw
    exact jet p aff inside sur f w ((kerA _).mp hw)
  have mixed : MixedPencil A B r μ K δ :=
    fun a na => ⟨(fib a na).2.2.1,(fib a na).2.2.2.1⟩
  have prime (u v) (h : r u = 0) : μ u v ∈ K := (fib x xn).1 u v (LinearMap.mem_ker.mpr h)
  refine ⟨mixedPencil_surjective A B r μ K δ inj onto prime mixed x y xn yn,
    mixedPencil_loss A B r μ K δ inj onto prime mixed x y xn yn e (fib x xn).2.1 ν G ?_ ?_⟩
  · exact fun w hw => ((fib x xn).2.2.2.2 w (link w hw)).1
  · exact fun a na w hw => ((fib a na).2.2.2.2 w (link w hw)).2

end
end FanoThreefolds.PanelE.GenusBound.Ratio
