import FanoThreefolds.NativeGenusBoundResidualProducts
import FanoThreefolds.NativeGenusBoundNumerics
import FanoThreefolds.PanelEAnticanonical
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.LocallyPrincipal

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace
open Stacks.NonvanishingOpen (nonvanishingOpen)
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf)

universe u v
namespace FanoThreefolds.PanelE.GenusBound.Point
open LowGenus

attribute [local instance] recognitionDivisorInvertible
@[instance_reducible] noncomputable local instance primitiveSurfaceTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {S X Y : Scheme.{u}}

/-- An integral divisor of dimension at most two containing a closed
surface must have exactly its support. -/
theorem surface_support_eq (P D : Y.IdealSheafData) [IsIntegral D.subscheme]
    (hp : topologicalKrullDim P.subscheme = 2) (hd : topologicalKrullDim D.subscheme ≤ 2)
    (inc : (P.support : Set Y) ⊆ D.support) :
    (P.support : Set Y) = (D.support : Set Y) := by
  have irr : IsIrreducible (D.support : Set Y) :=
    isIrreducible_iff_irreducibleSpace.mpr (show IrreducibleSpace D.subscheme from inferInstance)
  refine Set.Subset.antisymm inc ?_
  by_contra no
  have small : topologicalKrullDim P.subscheme ≤ 1 :=
    topologicalKrullDim_le_pred_of_ssubset (n := 2) P.support.isClosed irr
      ⟨inc,no⟩ hd
  rw [hp] at small
  exact (by decide : ¬ (2 : WithBot ℕ∞) ≤ 1) small

variable [IsAlgClosed k] [CharZero k]

set_option maxHeartbeats 500000 in
/-- An arbitrary subsystem of dimension at least two of the primitive
anticanonical series has no surface in its base locus. -/
theorem primitive_surface {V : Type v} [AddCommGroup V] [Module k V]
    (s : Y ⟶ Spec (.of k)) [variety : IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim Y = 3) {d : ℤ} (v : AtVolume s dim d)
    (R : V →ₗ[k] globalSectionsOverField k s (sheafDual (canonicalBundle s)))
    (inj : Function.Injective R) (rank : 2 ≤ Module.finrank k V)
    (P : Y.IdealSheafData) (hp : topologicalKrullDim P.subscheme = 2) :
    letI := PanelG.threefoldAnticanonicalInvertible s dim
    ¬ ∀ a : V, (P.support : Set Y) ⊆ (zeroScheme Y (sheafDual (canonicalBundle s)) (R a)).support := by
  let H := sheafDual (canonicalBundle s)
  letI invH : Stacks.Ample.IsInvertibleModule Y H := PanelG.threefoldAnticanonicalInvertible s dim
  change ¬ ∀ a : V, (P.support : Set Y) ⊆ (zeroScheme Y H (R a)).support
  letI : IsIntegral Y := variety.toIsVariety.toIsIntegral
  obtain ⟨gen,fin,_⟩ := intrinsic_numbers s dim v.1 v.2.1 v.2.2.1
  letI : FiniteDimensional k (globalSectionsOverField k s H) := fin
  letI : Nontrivial V := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  obtain ⟨a,ha⟩ := exists_ne (0 : V)
  let t := Stacks.SheafOfModules.sectionsOfTop H (R a)
  have nz : t.eval (op ⊤) ≠ 0 :=
    (Stacks.SheafOfModules.sectionsOfTop_eval_top H (R a)).trans_ne ((map_ne_zero_iff R inj).mpr ha)
  let D := zeroScheme Y H (t.eval (op ⊤))
  letI : IsIntegral D.subscheme := primitiveAmpleMember_isIntegral s dim H v.1 gen t nz
  letI : IsEffectiveCartierDivisor D := isEffectiveCartierDivisor_zeroScheme_of_ne_zero H _ nz
  have hd : topologicalKrullDim D.subscheme ≤ 2 :=
    topologicalKrullDim_subscheme_le_of_isEffectiveCartierDivisor_of_isProper k s (𝟙 Y) 2 dim.le D
  intro all
  have eq : (P.support : Set Y) = (D.support : Set Y) := by
    refine surface_support_eq P D hp hd ?_
    unfold D
    rw [show t.eval (op ⊤) = R a from Stacks.SheafOfModules.sectionsOfTop_eval_top H (R a)]
    exact all a
  let w : globalSectionsOverField k s H := t.eval (op ⊤)
  have contained : LinearMap.range R ≤ Submodule.span k {w} := by
    rintro _ ⟨b,rfl⟩
    rw [show Submodule.span k {w} = LinearMap.ker (recognitionRestriction s H D.subschemeι) from
      (anticanonicalMemberKernel s dim H (Iso.refl H) v.1 t nz).2.symm]
    have vanish : pullbackGlobalSections D.subschemeι H (R b) = 0 := by
      by_contra ne
      have live := fixedPrime_nonvanishing D H (R b) ne
      apply (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme H (R b) _).mp live
      apply all b
      rw [eq]
      exact (genericPoint D.subscheme).2
    exact (pullbackGlobalSections_eq_pullbackSectionTop D.subschemeι H (R b)).symm.trans vanish
  have low := Submodule.finrank_mono contained
  rw [LinearMap.finrank_range_of_inj inj,finrank_span_singleton (show w ≠ 0 from nz)] at low
  omega

/-- Removing any common Cartier factor on a modification preserves the
absence of a fixed surface with two-dimensional image. -/
theorem residual_meets_surface [IsIntegral X]
    (s : Y ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim Y = 3) {d : ℤ} (v : AtVolume s dim d)
    (f : X ⟶ Y) [IsIso f.c]
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D]
    (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M]
    (e : M ⊗ divisorSheaf D ≅ (Scheme.Modules.pullback f).obj (sheafDual (canonicalBundle s)))
    (rank : 2 ≤ Module.finrank k (globalSectionsOverField k (f ≫ s) M))
    (i : S ⟶ X) [QuasiCompact (i ≫ f)] (image : topologicalKrullDim (i ≫ f).image = 2) :
    ∃ t : Γ(M, ⊤), pullbackGlobalSections i M t ≠ 0 := by
  let H := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule Y H := PanelG.threefoldAnticanonicalInvertible s dim
  obtain ⟨R,inj,compare⟩ := lift_system s f H M D e (f ≫ s) rfl
    (LinearMap.id : globalSectionsOverField k (f ≫ s) M →ₗ[k] globalSectionsOverField k (f ≫ s) M)
    Function.injective_id
  by_contra! none
  refine primitive_surface s dim v R inj rank (i ≫ f).ker image ?_
  intro a
  rw [Scheme.Hom.support_ker]
  refine closure_minimal ?_ (zeroScheme Y H (R a)).support.isClosed
  rintro _ ⟨z,rfl⟩
  by_contra outside
  have live := (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme H (R a) (f (i z))).2 outside
  have hit : i z ∈ nonvanishingOpen X M a := ((compare a (i z)).mp live).2
  letI := isInvertible_pullbackObj i M
  have pre : z ∈ Stacks.Ample.nonvanishingLocus ((Scheme.Modules.pullback i).obj M)
      (pullbackGlobalSections i M a) := by
    change z ∈ nonvanishingOpen S ((Scheme.Modules.pullback i).obj M) (pullbackGlobalSections i M a)
    rw [Stacks.AlgebraicGeometry.GeneratingSectionsRestrict.nonvanishingOpen_pullbackGlobalSections]
    exact hit
  rw [none,Stacks.Ample.nonvanishingLocus_zero] at pre
  exact pre

end FanoThreefolds.PanelE.GenusBound.Point
