import FanoThreefolds.NativeGenusBoundCriticalFibre
import FanoThreefolds.NativeGenusBoundImageProducts

/-! The fibre comparison on a curve inside the threefold. All
coordinate calculations take place in the affine coordinate ring
of an open containing the mark, with a single choice of frame. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory Module
open Stacks.ProjectiveFromSections (resT)
open FanoThreefolds.PanelE.PointProjAtlas (openCoeffHom)

universe u v w z
namespace FanoThreefolds.PanelE.GenusBound.Ratio
open Point
noncomputable section

attribute [local instance] recognitionDivisorInvertible
@[instance_reducible] noncomputable local instance geometricFibreTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X C S : Scheme.{u}}
    {V : Type v} [AddCommGroup V] [Module k V]
    {W : Type w} [AddCommGroup W] [Module k W]
    {E : Type z} [AddCommGroup E] [Module k E]

private theorem both_orders {A : Type*} [CommRing A] [Algebra k A]
    (μ : V →ₗ[k] V →ₗ[k] W) (r : V →ₗ[k] A) (T : W →ₗ[k] A)
    (prod : ∀ x y, T (μ x y) = r x * r y) (I m : Ideal A) (inside : I ≤ m)
    (U : Submodule k V) (form : ∀ x, x ∈ U → r x ∈ I)
    (w : W) (hw : w ∈ pairSpace μ U) : T w ∈ I ∧ T w ∈ m^2 := by
  have sub : pairSpace μ U ≤ ((I ⊓ m^2).restrictScalars k).comap T := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨x,y⟩,rfl⟩
    change T (μ x y) ∈ I ⊓ m^2
    rw [prod,pow_two]
    have fx := form _ x.property
    have fy := form _ y.property
    exact ⟨I.mul_mem_right _ fx,Ideal.mul_mem_mul (inside fx) (inside fy)⟩
  exact sub hw

private theorem over_mark (f : S ⟶ X) (s : X ⟶ Spec (.of k)) [IsIso (f ≫ s)] (x : S)
    (U : X.Opens) (h : f x ∈ U) : ⊤ ≤ f ⁻¹ᵁ U := by
  intro y _
  have eq : y = x := (f ≫ s).homeomorph.injective (Subsingleton.elim _ _)
  exact eq.symm ▸ (show x ∈ f ⁻¹ᵁ U from h)

variable (s : X ⟶ Spec (.of k)) (i : C ⟶ X) (M : X.Modules)
    [Stacks.Ample.IsInvertibleModule X M]

abbrev curveForms (R : V →ₗ[k] globalSectionsOverField k s M) :=
  (recognitionRestriction s M i).comp R

abbrev curveKernel (T : W →ₗ[k] globalSectionsOverField k s (M ⊗ M)) :=
  LinearMap.ker ((recognitionRestriction s (M ⊗ M) i).comp T)

/-- Products in the complete system with both factors vanishing
on the curve, including the sections beyond the chosen subsystem. -/
def doubleSpace : Submodule k (globalSectionsOverField k s (M ⊗ M)) :=
  pairSpace (productMap s M) (LinearMap.ker (recognitionRestriction s M i))

theorem map_into_double (μ : V →ₗ[k] V →ₗ[k] W)
    (R : V →ₗ[k] globalSectionsOverField k s M)
    (T : W →ₗ[k] globalSectionsOverField k s (M ⊗ M))
    (prod : ∀ x y, T (μ x y) = productMap s M (R x) (R y)) :
    pairSpace μ (LinearMap.ker (curveForms s i M R)) ≤ (doubleSpace s i M).comap T := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨x,y⟩,rfl⟩
  change T (μ x y) ∈ doubleSpace s i M
  rw [prod]
  exact pair_mem (productMap s M) (LinearMap.ker (recognitionRestriction s M i))
    ⟨R x,x.property⟩ ⟨R y,y.property⟩

variable [IsIntegral X] [IsIntegral C] [IsLocallyNoetherian C] [IsClosedImmersion i]
    [FiniteDimensional k V] [FiniteDimensional k W] [FiniteDimensional k E]
    [IsAlgClosed k] [CharZero k]

set_option maxHeartbeats 600000 in
/-- At any rational point on the curve, the normal fibre of a
critical system is full. A section represented by a sum of products
in the larger system with both factors vanishing on the curve also
satisfies the mixed condition in the original system. -/
theorem geometric_fibre (μ : V →ₗ[k] V →ₗ[k] W) (crit : Critical μ)
    (swap : ∀ x y, μ x y = μ y x)
    (R : V →ₗ[k] globalSectionsOverField k s M)
    (T : W →ₗ[k] globalSectionsOverField k s (M ⊗ M))
    (prod : ∀ x y, T (μ x y) = productMap s M (R x) (R y))
    (charts : ChartGeneration s M R)
    (e : ℕ) (pos : 1 ≤ e) (small : e ≤ 2)
    (dim : finrank k V = finrank k (LinearMap.ker (curveForms s i M R)) + e + 1)
    (cut : finrank k W ≤ finrank k (curveKernel s i M T) + 2 * e + 1)
    (p : S ⟶ C) [IsIso ((p ≫ i) ≫ s)] [IsAffine S]
    (P : Submodule k V)
    (mark : ∀ x, x ∈ P ↔ pullbackGlobalSections p ((Scheme.Modules.pullback i).obj M)
      (curveForms s i M R x) = 0)
    (δ : curveKernel s i M T →ₗ[k] E) (J : Submodule k E) (rank : finrank k (E ⧸ J) ≤ 2)
    (jet : ∀ {U : X.Opens} (_ : IsAffineOpen U) (inside : ⊤ ≤ (p ≫ i) ⁻¹ᵁ U),
      Function.Surjective ((p ≫ i).appLE U ⊤ inside).hom →
      ∀ (f : Γ(M ⊗ M,U) ≃ₗ[Γ(X,U)] Γ(X,U)) (w : curveKernel s i M T), δ w ∈ J →
        f (resT (L:=M ⊗ M) U (T w)) ∈ RingHom.ker ((p ≫ i).appLE U ⊤ inside).hom ^ 2) :
    let B := LinearMap.ker (curveForms s i M R)
    let K := curveKernel s i M T
    (∀ x y, x ∈ B → μ x y ∈ K) ∧ finrank k W = finrank k K + 2 * e + 1 ∧
      (∀ t : E, ∃ w : K, t - δ w ∈ J) ∧
      (∀ w : K, δ w ∈ J ↔ w.val ∈ mixedSpace μ B P) ∧
      ∀ w, T w ∈ doubleSpace s i M → w ∈ K ∧ w ∈ mixedSpace μ B P := by
  intro B K
  let z : S := inv ((p ≫ i) ≫ s) (IsLocalRing.closedPoint k)
  obtain ⟨U,hu,aff,big,ft,u,good,one,gen⟩ := charts ((p ≫ i) z)
  letI := (openCoeffHom s U).hom.toAlgebra
  letI : Algebra.FiniteType k Γ(X,U) := ft
  letI : Nonempty U := ⟨⟨(p ≫ i) z,hu⟩⟩
  letI : Nonempty (i ⁻¹ᵁ U) := ⟨⟨p z,hu⟩⟩
  let ins := over_mark (p ≫ i) s z U hu
  let I := RingHom.ker (i.appLE U (i ⁻¹ᵁ U) le_rfl).hom
  let m := RingHom.ker ((p ≫ i).appLE U ⊤ ins).hom
  have included : I ≤ m := curve_le_mark i p ins
  obtain ⟨sur,max,⟨res⟩⟩ := point_kernel s (p ≫ i) ins
  letI : m.IsMaximal := max
  letI : I.IsPrime := RingHom.ker_isPrime (i.appLE U (i ⁻¹ᵁ U) le_rfl).hom
  letI : Stacks.Ample.IsInvertibleModule X (M ⊗ M) :=
    inferInstanceAs (Stacks.Ample.IsInvertibleModule X (Scheme.Modules.tensorObj M M))
  let f := readBasis (R u) good
  obtain ⟨g,hg⟩ := square_frame s M (R u) good
  let r := (frameMap s f).comp R
  let A := (frameMap s g).comp T
  have hprod (x y) : A (μ x y) = r x * r y :=
    (congrArg (frameMap s g) (prod x y)).trans (hg _ _)
  have forms (x) : x ∈ B ↔ r x ∈ I := by
    change x ∈ LinearMap.ker (curveForms s i M R) ↔ _
    rw [LinearMap.mem_ker]
    exact frame_on_curve s i aff (aff.preimage i) le_rfl f (R x)
  have squares (w) : w ∈ K ↔ A w ∈ I := by
    change w ∈ LinearMap.ker ((recognitionRestriction s (M ⊗ M) i).comp T) ↔ _
    rw [LinearMap.mem_ker]
    exact frame_on_curve s i aff (aff.preimage i) le_rfl g (T w)
  have point (x) : x ∈ P ↔ r x ∈ m :=
    (mark x).trans (frame_at_point s i p aff ins f (R x))
  obtain ⟨count,onto,mixed,test⟩ := critical_fibre μ crit swap r A hprod u one gen big m res I
    included B P K forms point squares e pos small dim cut δ J rank (jet aff ins sur g)
  refine ⟨fun x y h => (squares _).mpr ?_,count,onto,mixed,fun w hw => ?_⟩
  · rw [hprod]
    exact I.mul_mem_right _ ((forms _).mp h)
  · have full (x) (h : x ∈ LinearMap.ker (recognitionRestriction s M i)) :
        frameMap s f x ∈ I :=
      (frame_on_curve s i aff (aff.preimage i) le_rfl f x).mp (LinearMap.mem_ker.mp h)
    have zero := both_orders (productMap s M) (frameMap s f) (frameMap s g) hg I m
      included _ full (T w) hw
    have kw := (squares w).mpr zero.1
    exact ⟨kw,test w kw zero.2⟩

end
end FanoThreefolds.PanelE.GenusBound.Ratio
