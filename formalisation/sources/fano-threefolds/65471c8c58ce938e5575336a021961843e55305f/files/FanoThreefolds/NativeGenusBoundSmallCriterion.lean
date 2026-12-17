import MMP.AlgebraicGeometry.MMP.Contraction.SmallContractionBasics
import MMP.AlgebraicGeometry.MMP.Abundance.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.DenseOpenIso

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u
namespace FanoThreefolds.PanelE.GenusBound.Point

variable {k : Type u} [Field k] {X Y : Scheme.{u}}

theorem birational_mori [IsIntegral X] [IsIntegral Y]
    (g : X ⟶ Y) [LocallyOfFiniteType g] (bir : IsBirational g) :
    MMP.Mori.IsBirationalMorphism g := by
  letI : Finite (irreducibleComponents X) := by
    rw [irreducibleComponents_eq_singleton]
    exact Set.finite_singleton _
  letI : Finite (irreducibleComponents Y) := by
    rw [irreducibleComponents_eq_singleton]
    exact Set.finite_singleton _
  obtain ⟨U,V,inc,dU,dV,e⟩ := exists_dense_opens_isIso_resLE_of_isBirational g bir
    (Or.inl ⟨inferInstance,inferInstance⟩)
  exact MMP.Flips.isBirationalMorphism_of_isIso_resLE g U V dU.nonempty dV.nonempty inc e

private theorem height_one {a : ℕ∞} (h : (2 : WithBot ℕ∞) + (a : WithBot ℕ∞) = 3) :
    a = 1 := by
  rw [add_comm] at h
  have h₁ : (a : WithBot ℕ∞) + 1 = 2 :=
    ENat.WithBot.add_one_cancel.mp (show (a : WithBot ℕ∞) + 1 + 1 = 2 + 1 by
      rw [add_assoc]
      exact h)
  have h₂ : (a : WithBot ℕ∞) = 1 :=
    ENat.WithBot.add_one_cancel.mp (show (a : WithBot ℕ∞) + 1 = 1 + 1 from h₁)
  exact WithBot.coe_injective (show (a : WithBot ℕ∞) = ((1 : ℕ∞) : WithBot ℕ∞) from h₂)

private theorem dim_subscheme (I : X.IdealSheafData) :
    topologicalKrullDim I.subscheme = topologicalKrullDim (I.support : Set X) := by
  rw [← I.range_subschemeι]
  exact I.subschemeι.isClosedEmbedding.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq

theorem surface_of_prime [IsIntegral X] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (dim : topologicalKrullDim X = 3) (D : AlgebraicGeometry.PrimeDivisor X) :
    topologicalKrullDim D.idealSheaf.subscheme = 2 := by
  have h := MMP.Flips.topologicalKrullDim_closure_singleton_add_coheight s D.genericPoint
  rw [dim,D.coheight_genericPoint,WithBot.coe_one] at h
  refine (dim_subscheme D.idealSheaf).trans ?_
  change topologicalKrullDim D.support = 2
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
  exact ENat.WithBot.add_one_cancel.mp (h.trans rfl)

/-- A prime divisor with two-dimensional image under a proper morphism
to a threefold maps onto the support of an actual prime divisor. -/
theorem image_prime_of_surface [IsIntegral Y] (r : Y ⟶ Spec (.of k)) [LocallyOfFiniteType r]
    (dy : topologicalKrullDim Y = 3) (g : X ⟶ Y) [IsProper g] (D : AlgebraicGeometry.PrimeDivisor X)
    (image : topologicalKrullDim (D.idealSheaf.subschemeι ≫ g).image = 2) :
    ∃ Q : MMP.Mori.PrimeDivisor Y, g '' D.support = Q.support := by
  let i := D.idealSheaf.subschemeι
  have rng : Set.range (i ≫ g) = g '' D.support := by
    change Set.range (g ∘ i) = _
    rw [Set.range_comp]
    exact congrArg (Set.image g) D.idealSheaf.range_subschemeι
  have close : g '' D.support = closure ({g D.genericPoint} : Set Y) := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure,
      ← g.isClosedMap.closure_image_eq_of_continuous g.continuous,Set.image_singleton]
  have dim : topologicalKrullDim (closure ({g D.genericPoint} : Set Y)) = 2 := by
    have eq : ((i ≫ g).ker.support : Set Y) = closure ({g D.genericPoint} : Set Y) := by
      rw [Scheme.Hom.support_ker,(i ≫ g).isClosedMap.isClosed_range.closure_eq,rng,close]
    rw [← eq]
    exact (dim_subscheme (i ≫ g).ker).symm.trans image
  have h := MMP.Flips.topologicalKrullDim_closure_singleton_add_coheight r (g D.genericPoint)
  rw [dim,dy] at h
  refine ⟨AlgebraicGeometry.PrimeDivisor.ofCoheightOne (g D.genericPoint) (height_one h),close.trans ?_⟩
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure,AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne]

/-- A proper birational map of normal threefolds that preserves the
dimension of all integral closed surfaces is a small contraction,
including the structure-sheaf comparison on every open. -/
theorem small_of_surfaces (r : Y ⟶ Spec (.of k)) (hy : MMP.Mori.IsNormalVariety k r)
    (dy : topologicalKrullDim Y = 3) (g : X ⟶ Y) [IsProper g]
    (hx : MMP.Mori.IsNormalVariety k (g ≫ r)) (dx : topologicalKrullDim X = 3)
    (bir : IsBirational g)
    (surfaces : ∀ (T : Scheme.{u}) [IsIntegral T] (i : T ⟶ X) [IsClosedImmersion i],
      topologicalKrullDim T = 2 → topologicalKrullDim (i ≫ g).image = 2) :
    MMP.Flips.IsSmall k r (g ≫ r) g := by
  letI := hy.1
  letI := hx.1
  letI : IsIntegral X := hx.1.toIsIntegral
  letI : IsIntegral Y := hy.1.toIsIntegral
  refine MMP.Flips.isSmall_of_forall_primeDivisor_image hy g hx (birational_mori g bir) ?_
  intro D
  letI := D.integral
  exact image_prime_of_surface r dy g D
    (surfaces D.idealSheaf.subscheme D.idealSheaf.subschemeι (surface_of_prime (g ≫ r) dx D))

end FanoThreefolds.PanelE.GenusBound.Point
