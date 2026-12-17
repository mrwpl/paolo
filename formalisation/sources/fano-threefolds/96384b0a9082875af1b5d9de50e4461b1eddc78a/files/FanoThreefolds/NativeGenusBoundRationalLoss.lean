import FanoThreefolds.NativeGenusBoundCurveCoordinates
import FanoThreefolds.NativeGenusBoundPencilLoss

/-! Projecting a critical image from a smooth rational line or conic.
The normal derivative comes from the original subsystem. The loss
of products also applies to the complete linear system. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory Module
open MMP.Mori (degreeOn)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelG.RegularCut (cutTwist)

universe u v w z
namespace FanoThreefolds.PanelE.GenusBound.Ratio
open Point
noncomputable section

attribute [local instance] recognitionDivisorInvertible
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
attribute [local instance] PanelG.RegularCut.cutTwistInvertible PanelG.RegularCut.cutBaseInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
@[instance_reducible] noncomputable local instance rationalLossTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X C : Scheme.{u}} {m : ℕ}
    {V : Type v} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {W : Type w} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    {H : Type z} [AddCommGroup H] [Module k H] [FiniteDimensional k H]

private theorem sections_rank {B : Type*} [AddCommGroup B] [Module k B] (r : V →ₗ[k] B)
    (e : ℕ) (h : finrank k B = e + 1) :
    finrank k V ≤ finrank k (LinearMap.ker r) + e + 1 ∧
    (Function.Surjective r → finrank k V = finrank k (LinearMap.ker r) + e + 1) := by
  letI : Module.Finite k B := Module.finite_of_finrank_pos (by omega)
  have eq := r.finrank_range_add_finrank_ker
  have low := (LinearMap.range r).finrank_le
  refine ⟨by omega,fun sur => ?_⟩
  rw [LinearMap.range_eq_top.mpr sur,finrank_top] at eq
  omega

variable [IsAlgClosed k] [CharZero k]

private theorem curve_ranks (s : X ⟶ Spec (.of k)) (i : C ⟶ X)
    [IsClosedImmersion i] [IsIntegral C] [IsProper (i ≫ s)]
    (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M]
    (R : V →ₗ[k] globalSectionsOverField k s M)
    (T : W →ₗ[k] globalSectionsOverField k s (M ⊗ M))
    (charts : FullCharts s M R) (d : topologicalKrullDim C ≤ 1) (zero : genus (i ≫ s) = 0)
    (e : ℕ) (pos : 1 ≤ e) (small : e ≤ 2) (deg : degreeOn k s i d M = (e : ℤ)) :
    Function.Surjective (curveForms s i M R) ∧
    finrank k V = finrank k (LinearMap.ker (curveForms s i M R)) + e + 1 ∧
    finrank k W ≤ finrank k (curveKernel s i M T) + 2 * e + 1 := by
  letI : Stacks.Ample.IsInvertibleModule X (M ⊗ M) :=
    inferInstanceAs (Stacks.Ample.IsInvertibleModule X (Scheme.Modules.tensorObj M M))
  have onto := rational_coordinates s i M R charts d zero e pos small deg
  have rank := rational_sections (i ≫ s) d zero ((Scheme.Modules.pullback i).obj M) e pos deg
  have twice := square_degree s i d M
  rw [deg] at twice
  have rank₂ := rational_sections (i ≫ s) d zero ((Scheme.Modules.pullback i).obj (M ⊗ M))
    (2*e) (by omega) (twice.trans (by push_cast <;> rfl))
  exact ⟨onto,(sections_rank (curveForms s i M R) e rank).2 onto,
    (sections_rank ((recognitionRestriction s (M ⊗ M) i).comp T) (2*e) rank₂).1⟩

variable (s : X ⟶ Spec (.of k)) [vx : IsProjectiveVariety k s] [Smooth s]
    (dx : topologicalKrullDim X = 3)
    (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M]

set_option maxHeartbeats 650000 in
/-- The section and derivative conditions at the centre impose at
least 6e+5−a independent conditions, also after enlarging the space
of quadrics. Here a denotes the actual anticanonical degree. -/
theorem rational_loss (μ : V →ₗ[k] V →ₗ[k] W) (crit : Critical μ)
    (swap : ∀ x y, μ x y = μ y x)
    (R : V →ₗ[k] globalSectionsOverField k s M)
    (T : W →ₗ[k] globalSectionsOverField k s (M ⊗ M))
    (prod : ∀ x y, T (μ x y) = productMap s M (R x) (R y))
    (charts : ChartGeneration s M R) (full : FullCharts s M R)
    (D : X.IdealSheafData) [IsIntegral D.subscheme] [IsProper (D.subschemeι ≫ s)]
    [Smooth (D.subschemeι ≫ s)] (d : topologicalKrullDim D.subscheme = 1)
    (zero : genus (D.subschemeι ≫ s) = 0) (e : ℕ) (pos : 1 ≤ e) (small : e ≤ 2)
    (deg : degreeOn k s D.subschemeι d.le M = (e : ℤ))
    (ν : W →ₗ[k] H) (G : Submodule k H)
    (link : ∀ w, ν w ∈ G → T w ∈ doubleSpace s D.subschemeι M) :
    let A := sheafDual (canonicalBundle s)
    letI := PanelG.threefoldAnticanonicalInvertible s dx
    let i := D.subschemeι
    let E := twistedConormal i (M ⊗ M)
    finrank k V = finrank k (LinearMap.ker (curveForms s i M R)) + e + 1 ∧
    ((finrank k G : ℤ) + 6 * e + 5 - degreeOn k s i d.le A ≤ (finrank k H : ℤ)) ∧
    ∃ δ : curveKernel s i M T →ₗ[k] globalSectionsOverField k (i ≫ s) E,
      TestsJets s M i T E δ ∧ Function.Surjective δ := by
  let A := sheafDual (canonicalBundle s)
  letI := PanelG.threefoldAnticanonicalInvertible s dx
  let i := D.subschemeι
  let E := twistedConormal i (M ⊗ M)
  letI : IsIntegral X := vx.toIsVariety.toIsIntegral
  letI : IsProper s := isProper_of_isProjectiveMorphism s vx.isProjective
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : IsLocallyNoetherian D.subscheme := LocallyOfFiniteType.isLocallyNoetherian i
  letI : IsCurve k (i ≫ s) := { toIsIntegral := inferInstance, topologicalKrullDim_eq_one := d }
  obtain ⟨onto,rank,cut⟩ := curve_ranks s i M R T full d.le zero e pos small deg
  obtain ⟨Q,hQ,degQ,x,y,xn,yn⟩ := rational_pencil (i ≫ s) d.le zero
  letI := hQ
  obtain ⟨free,finite,lower⟩ := rational_normal_bound s dx i d zero M
  letI : SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} E 2 := free
  letI : FiniteDimensional k (globalSectionsOverField k (i ≫ s) E) := finite
  obtain ⟨δ,jet⟩ := derivative_exists s M D T
  obtain ⟨sur,loss⟩ := pencil_loss s M i μ crit swap R T prod charts e pos small onto rank cut
    d.le Q degQ x y xn yn E δ jet ν G link
  refine ⟨rank,?_,δ,jet,sur⟩
  have lb : 4 * (e : ℤ) + 4 - degreeOn k s i d.le A ≤
      (finrank k (globalSectionsOverField k (i ≫ s) E) : ℤ) := by
    rw [← deg]
    exact lower
  change (finrank k G : ℤ) + 6 * e + 5 - degreeOn k s i d.le A ≤ (finrank k H : ℤ)
  omega

private theorem loss_forces_degree (μ : V →ₗ[k] V →ₗ[k] W) (crit : Critical μ)
    (U : Submodule k V) (e : ℕ) (small : e ≤ 2) (rank : finrank k V = finrank k U + e + 1)
    (a : ℤ) (loss : (finrank k (pairSpace μ U) : ℤ) + 6 * e + 5 - a ≤ (finrank k W : ℤ)) :
    (e : ℤ) + 1 ≤ a := by
  obtain ⟨size,upper,lower⟩ := crit
  have bound := lower U (by omega) (by omega)
  omega

/-- The useful numerical comparisons on a polarized threefold.
The first inequality is on the anticanonical degree, and the last
two assertions use the complete space of sections. -/
def CurveEstimates (D : X.IdealSheafData) [IsProper (D.subschemeι ≫ s)]
    (d : topologicalKrullDim D.subscheme = 1) (e : ℕ) : Prop :=
  let A := sheafDual (canonicalBundle s)
  letI := PanelG.threefoldAnticanonicalInvertible s dx
  let a := degreeOn k s D.subschemeι d.le A
  (e : ℤ) + 1 ≤ a ∧
  finrank k (globalSectionsOverField k s M) =
    finrank k (LinearMap.ker (recognitionRestriction s M D.subschemeι)) + e + 1 ∧
  (finrank k (doubleSpace s D.subschemeι M) : ℤ) + 6 * e + 5 - a ≤
    (finrank k (globalSectionsOverField k s (M ⊗ M)) : ℤ)

set_option maxHeartbeats 600000 in
theorem critical_curve_estimates (μ : V →ₗ[k] V →ₗ[k] W) (crit : Critical μ)
    (swap : ∀ x y, μ x y = μ y x)
    (R : V →ₗ[k] globalSectionsOverField k s M)
    (T : W →ₗ[k] globalSectionsOverField k s (M ⊗ M))
    (prod : ∀ x y, T (μ x y) = productMap s M (R x) (R y))
    (charts : ChartGeneration s M R) (full : FullCharts s M R)
    (D : X.IdealSheafData) [IsIntegral D.subscheme] [IsProper (D.subschemeι ≫ s)]
    [Smooth (D.subschemeι ≫ s)] (d : topologicalKrullDim D.subscheme = 1)
    (zero : genus (D.subschemeι ≫ s) = 0) (e : ℕ) (pos : 1 ≤ e) (small : e ≤ 2)
    (deg : degreeOn k s D.subschemeι d.le M = (e : ℤ)) :
    CurveEstimates s dx M D d e := by
  letI : IsProper s := isProper_of_isProjectiveMorphism s vx.isProjective
  letI : Stacks.Ample.IsInvertibleModule X (M ⊗ M) :=
    inferInstanceAs (Stacks.Ample.IsInvertibleModule X (Scheme.Modules.tensorObj M M))
  letI : M.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k s M
  letI : (M ⊗ M : X.Modules).IsCoherent := SheafOfModules.isCoherent_of_isInvertible k s (M ⊗ M)
  letI : FiniteDimensional k (globalSectionsOverField k s M) := recognitionSectionsFinite s M
  letI : FiniteDimensional k (globalSectionsOverField k s (M ⊗ M)) := recognitionSectionsFinite s (M ⊗ M)
  let i := D.subschemeι
  let U := LinearMap.ker (curveForms s i M R)
  have link (w : W) (hw : (LinearMap.id : W →ₗ[k] W) w ∈ pairSpace μ U) :
      T w ∈ doubleSpace s i M := map_into_double s i M μ R T prod hw
  obtain ⟨rank,loss,_⟩ := rational_loss s dx M μ crit swap R T prod charts full D d zero
    e pos small deg (LinearMap.id : W →ₗ[k] W) (pairSpace μ U) link
  obtain ⟨_,all_loss,_⟩ := rational_loss s dx M μ crit swap R T prod charts full D d zero
    e pos small deg T (doubleSpace s i M) (fun _ h => h)
  have onto : Function.Surjective (recognitionRestriction s M i) := by
    intro v
    obtain ⟨u,h⟩ := rational_coordinates s i M R full d.le zero e pos small deg v
    exact ⟨R u,h⟩
  have rankAll := rational_sections (i ≫ s) d.le zero ((Scheme.Modules.pullback i).obj M) e pos deg
  exact ⟨loss_forces_degree μ crit U e small rank _ loss,
    (sections_rank (recognitionRestriction s M i) e rankAll).2 onto,all_loss⟩

section Embedded

variable {Y : Scheme.{u}} (q : Y ⟶ Spec (.of k)) [IsProjectiveVariety k q] [Smooth q]
    (dy : topologicalKrullDim Y = 3)

set_option maxHeartbeats 550000 in
/-- Specialize to the actual projective image and the original
product coordinates of a minimal failure on the Fano threefold. -/
theorem image_curve_estimates (μ : V →ₗ[k] V →ₗ[k] W) (real : Realized q dy μ)
    (crit : Critical μ) (b : Basis (Fin (m+1)) k V)
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k m)) [IsClosedImmersion j]
    [vx' : IsProjectiveVariety k (j ≫ projToSpecCoeff k m)] [Smooth (j ≫ projToSpecCoeff k m)]
    (dt : topologicalKrullDim X = 3) (products : ∀ l, ChartProducts μ b j l)
    (D : X.IdealSheafData) [IsIntegral D.subscheme]
    [IsProper (D.subschemeι ≫ j ≫ projToSpecCoeff k m)]
    [Smooth (D.subschemeι ≫ j ≫ projToSpecCoeff k m)] (d : topologicalKrullDim D.subscheme = 1)
    (zero : genus (D.subschemeι ≫ j ≫ projToSpecCoeff k m) = 0)
    (e : ℕ) (pos : 1 ≤ e) (small : e ≤ 2)
    (deg : degreeOn k (j ≫ projToSpecCoeff k m) D.subschemeι d.le (cutTwist j 1) = (e : ℤ)) :
    CurveEstimates (j ≫ projToSpecCoeff k m) dt (cutTwist j 1) D d e := by
  letI : IsIntegral X := vx'.toIsVariety.toIsIntegral
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (j ≫ projToSpecCoeff k m)
  obtain ⟨R,T,_,inj,fac⟩ := real
  letI := PanelG.threefoldAnticanonicalInvertible q dy
  have swap (x y) : μ x y = μ y x :=
    inj ((fac x y).trans ((productMap_comm q (sheafDual (canonicalBundle q))
      (R x) (R y)).trans (fac y x).symm))
  obtain ⟨_,B,prod⟩ := imageLinear_products b j μ products
  exact critical_curve_estimates (j ≫ projToSpecCoeff k m) dt (cutTwist j 1) μ crit swap
    (imageLinear b j) B prod (imageLinear_charts b j dt) (imageLinear_full b j)
    D d zero e pos small deg

end Embedded
end
end FanoThreefolds.PanelE.GenusBound.Ratio
