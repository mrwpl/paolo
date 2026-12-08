import StacksFrontier.AlgebraicGeometry.GlobalSectionsOverField.KernelPresentation
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Basis

noncomputable section

open AlgebraicGeometry CategoryTheory TensorProduct
open scoped TensorProduct

namespace FanoThreefolds.PanelE.PointCover

universe u v w

/-- The actual vector space of sections on an open over its own coefficient field. -/
abbrev Sec {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    (L : X.Modules) (U : X.Opens) := ↑(sectionsOverField k f L U)

variable {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]
  {X : Scheme.{u}} {Y : Scheme.{v}} {ι : Type w}
  (s : X ⟶ Spec (.of k)) (t : Y ⟶ Spec (.of K)) (L : X.Modules) (M : Y.Modules)
  (U : ι → X.Opens) (V : ι → Y.Opens)

/-- Actual comparisons on members of a finite cover and on their pairwise overlaps.
The two compatibilities are imposed only on restrictions of scalar-one pure tensors. -/
structure LocalComparison where
  piece (i : ι) : K ⊗[k] Sec s L (U i) ≃ₗ[K] Sec t M (V i)
  overlap (i j : ι) :
    K ⊗[k] Sec s L (U i ⊓ U j) ≃ₗ[K] Sec t M (V i ⊓ V j)
  left (i j : ι) (a : Sec s L (U i)) :
    overlap i j (1 ⊗ₜ[k] sectionsOverFieldRestrict k s L
      (inf_le_left : U i ⊓ U j ≤ U i) a) =
    sectionsOverFieldRestrict K t M (inf_le_left : V i ⊓ V j ≤ V i) (piece i (1 ⊗ₜ[k] a))
  right (i j : ι) (a : Sec s L (U j)) :
    overlap i j (1 ⊗ₜ[k] sectionsOverFieldRestrict k s L
      (inf_le_right : U i ⊓ U j ≤ U j) a) =
    sectionsOverFieldRestrict K t M (inf_le_right : V i ⊓ V j ≤ V j) (piece j (1 ⊗ₜ[k] a))

private def congrKernel {F : Type*} [Field F]
    {A B A' B' : Type*} [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
    [AddCommGroup A'] [Module F A'] [AddCommGroup B'] [Module F B']
    (d : A →ₗ[F] B) (d' : A' →ₗ[F] B') (e : A ≃ₗ[F] A') (f : B ≃ₗ[F] B')
    (comm : ∀ a, f (d a) = d' (e a)) : LinearMap.ker d ≃ₗ[F] LinearMap.ker d' where
  toFun x := ⟨e x.val, by
    change d' (e x.val) = 0
    rw [← comm, LinearMap.mem_ker.mp x.property, map_zero]⟩
  invFun y := ⟨e.symm y.val, by
    change d (e.symm y.val) = 0
    apply f.injective
    rw [comm, e.apply_symm_apply, LinearMap.mem_ker.mp y.property, map_zero]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv x := Subtype.ext (e.apply_symm_apply x.val)
  map_add' x y := Subtype.ext (e.map_add x.val y.val)
  map_smul' c x := Subtype.ext (e.map_smul c x.val)

private theorem squareOnScalar
    {A B : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    {C D : Type*} [AddCommGroup C] [Module K C] [AddCommGroup D] [Module K D]
    (e : K ⊗[k] A ≃ₗ[K] C) (f : K ⊗[k] B ≃ₗ[K] D)
    (r : A →ₗ[k] B) (r' : C →ₗ[K] D)
    (h : ∀ a, f (1 ⊗ₜ[k] r a) = r' (e (1 ⊗ₜ[k] a))) (c : K) (a : A) :
    f (c ⊗ₜ[k] r a) = r' (e (c ⊗ₜ[k] a)) := by
  rw [tmul_eq_smul_one_tmul c (r a), map_smul, h,
    tmul_eq_smul_one_tmul c a, map_smul, map_smul]

/-- A scalar extension of complete global sections, normalized on every member of the
provided covers. No morphism in a common category of schemes is required. -/
theorem exists_completeSectionsEquiv [Finite ι]
    (hU : ⨆ i, U i = ⊤) (hV : ⨆ i, V i = ⊤) (h : LocalComparison s t L M U V) :
    ∃ E : K ⊗[k] ↑(globalSectionsOverField k s L) ≃ₗ[K] ↑(globalSectionsOverField K t M),
      ∀ (c : K) (a : ↑(globalSectionsOverField k s L)) (i : ι),
      sectionsOverFieldRestrict K t M (le_top : V i ≤ ⊤) (E (c ⊗ₜ[k] a)) =
        h.piece i (c ⊗ₜ[k] sectionsOverFieldRestrict k s L (le_top : U i ≤ ⊤) a) := by
  classical
  letI := Fintype.ofFinite ι
  let P : (K ⊗[k] (∀ i, Sec s L (U i))) ≃ₗ[K] (∀ i, Sec t M (V i)) :=
    (piRight k K K _).trans (LinearEquiv.piCongrRight h.piece)
  let Q : (K ⊗[k] (∀ p : ι × ι, Sec s L (U p.1 ⊓ U p.2))) ≃ₗ[K]
        (∀ p : ι × ι, Sec t M (V p.1 ⊓ V p.2)) :=
    (piRight k K K _).trans (LinearEquiv.piCongrRight fun p => h.overlap p.1 p.2)
  let d := sectionsOverlapDiff k s L U
  let d' := sectionsOverlapDiff K t M V
  let D := AlgebraTensorModule.lTensor K K d
  have square (z) : Q (D z) = d' (P z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul c x =>
      funext p
      rcases p with ⟨i,j⟩
      change h.overlap i j (c ⊗ₜ[k]
        (sectionsOverFieldRestrict k s L (inf_le_left : U i ⊓ U j ≤ U i) (x i) -
         sectionsOverFieldRestrict k s L (inf_le_right : U i ⊓ U j ≤ U j) (x j))) =
        sectionsOverFieldRestrict K t M (inf_le_left : V i ⊓ V j ≤ V i) (h.piece i (c ⊗ₜ[k] x i)) -
        sectionsOverFieldRestrict K t M (inf_le_right : V i ⊓ V j ≤ V j) (h.piece j (c ⊗ₜ[k] x j))
      rw [tmul_sub, map_sub,
        squareOnScalar (h.piece i) (h.overlap i j) _ _ (h.left i j) c (x i),
        squareOnScalar (h.piece j) (h.overlap i j) _ _ (h.right i j) c (x j)]
    | add z w hz hw => simp only [map_add, hz, hw]
  let A := sectionsKerEquiv k s L U hU
  let B := sectionsKerEquiv K t M V hV
  let C := congrKernel D d' P Q square
  let E := ((A.baseChange k K _ _).trans (LinearMap.tensorKerEquiv K K d)).trans C
  refine ⟨E.trans B.symm, ?_⟩
  intro c a i
  exact (sectionsKerEquiv_symm_apply_coe K t M V hV (E (c ⊗ₜ[k] a)) i).trans (by rfl)

end FanoThreefolds.PanelE.PointCover
